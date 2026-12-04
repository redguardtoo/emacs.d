;;; tsr.el --- TypeScript/TSX Tree-sitter rename

;; Copyright (C) 2026 Chen Bin

;; Author: Chen Bin
;; Package-Version: 0.0.1
;; Package-Requires: ((emacs "29.1"))
;; Keywords: treesit, rename
;; URL: https://github.com/redguardtoo/tsr
;;
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;;
;; Rename TypeScript/TSX identifiers in the current buffer.
;; Uses built-in Tree-sitter.  No LSP required.
;;
;; Run `tsr-rename' on function and variable name.

;;; Code:

(require 'treesit)
(require 'seq)

(defconst tsr-scope-types
  '("program"
    "statement_block"
    "function_declaration"
    "function_expression"
    "arrow_function"
    "method_definition"
    "for_statement"
    "for_in_statement"
    "catch_clause")
  "Node types treated as lexical scopes.")

(defun tsr-same-node-p (tsr-a tsr-b)
  "Compare Tree-sitter nodes TSR-A and TSR-B."
  (and tsr-a tsr-b
       (equal (treesit-node-type tsr-a)
              (treesit-node-type tsr-b))
       (= (treesit-node-start tsr-a)
          (treesit-node-start tsr-b))
       (= (treesit-node-end tsr-a)
          (treesit-node-end tsr-b))))

(defun tsr-ancestor (tsr-node tsr-types)
  "Find nearest ancestor of TSR-NODE whose type is in TSR-TYPES."
  (while (and tsr-node
              (not (member (treesit-node-type tsr-node) tsr-types)))
    (setq tsr-node (treesit-node-parent tsr-node)))
  tsr-node)

(defun tsr-scope-chain (tsr-node)
  "Return enclosing scopes of TSR-NODE, from inner to outer."
  (let (tsr-result)
    (while tsr-node
      (when (member (treesit-node-type tsr-node) tsr-scope-types)
        (push tsr-node tsr-result))
      (setq tsr-node (treesit-node-parent tsr-node)))
    (nreverse tsr-result)))

(defun tsr-inside-field-p (tsr-node tsr-parent tsr-field)
  "Return non-nil if TSR-NODE is inside TSR-PARENT's TSR-FIELD."
  (let ((tsr-field-node
         (treesit-node-child-by-field-name tsr-parent tsr-field)))
    (and tsr-field-node
         (<= (treesit-node-start tsr-field-node)
             (treesit-node-start tsr-node))
         (>= (treesit-node-end tsr-field-node)
             (treesit-node-end tsr-node)))))

(defun tsr-declaration-p (tsr-node)
  "Whether TSR-NODE is a supported declaration identifier."
  (let ((tsr-parent (treesit-node-parent tsr-node)))
    (or
     ;; Simple let/const variable declaration.
     (and tsr-parent
          (equal (treesit-node-type tsr-parent) "variable_declarator")
          (tsr-same-node-p
           tsr-node
           (treesit-node-child-by-field-name tsr-parent "name"))
          (equal (treesit-node-type
                  (treesit-node-parent tsr-parent))
                 "lexical_declaration"))

     ;; Function declaration.
     (and tsr-parent
          (member (treesit-node-type tsr-parent)
                  '("function_declaration"
                    "generator_function_declaration"))
          (tsr-same-node-p
           tsr-node
           (treesit-node-child-by-field-name tsr-parent "name")))

     ;; Single-parameter arrow function.
     (and tsr-parent
          (equal (treesit-node-type tsr-parent) "arrow_function")
          (tsr-same-node-p
           tsr-node
           (treesit-node-child-by-field-name tsr-parent "parameter")))

     ;; Simple function parameters.
     (and tsr-parent
          (member (treesit-node-type tsr-parent)
                  '("required_parameter" "optional_parameter"))
          (or
           (tsr-same-node-p
            tsr-node
            (treesit-node-child-by-field-name tsr-parent "name"))
           (tsr-same-node-p
            tsr-node
            (treesit-node-child-by-field-name tsr-parent "pattern")))))))

(defun tsr-unsupported-declaration-p (tsr-node)
  "Whether TSR-NODE belongs to an unsupported declaration."
  (let ((tsr-current tsr-node)
        tsr-found)
    (while (and tsr-current (not tsr-found))
      (let ((tsr-type (treesit-node-type tsr-current)))
        (cond
         ;; Variable declarations: destructuring and var.
         ((equal tsr-type "variable_declarator")
          (setq tsr-found
                (tsr-inside-field-p
                 tsr-node tsr-current "name")))

         ;; Unsupported parameter patterns.
         ((member tsr-type
                  '("required_parameter" "optional_parameter"))
          (setq tsr-found
                (or
                 (tsr-inside-field-p
                  tsr-node tsr-current "name")
                 (tsr-inside-field-p
                  tsr-node tsr-current "pattern"))))

         ;; Catch parameters.
         ((equal tsr-type "catch_clause")
          (setq tsr-found
                (tsr-inside-field-p
                 tsr-node tsr-current "parameter")))

         ;; Other declaration kinds not supported yet.
         ((member tsr-type
                  '("class_declaration"
                    "abstract_class_declaration"
                    "interface_declaration"
                    "type_alias_declaration"
                    "enum_declaration"))
          (setq tsr-found
                (tsr-inside-field-p
                 tsr-node tsr-current "name")))

         ;; Imports are not handled by this renamer.
         ((equal tsr-type "import_statement")
          (setq tsr-found t))))
      (setq tsr-current (treesit-node-parent tsr-current)))
    (and tsr-found
         (not (tsr-declaration-p tsr-node)))))

(defun tsr-declaration-scope (tsr-node)
  "Return the binding scope of declaration TSR-NODE."
  (let ((tsr-parent (treesit-node-parent tsr-node)))
    (cond
     ;; Variable declaration.
     ((equal (treesit-node-type tsr-parent) "variable_declarator")
      (let* ((tsr-declaration (treesit-node-parent tsr-parent))
             (tsr-container (treesit-node-parent tsr-declaration)))
        (if (member (treesit-node-type tsr-container)
                    '("for_statement" "for_in_statement"))
            tsr-container
          (car (tsr-scope-chain tsr-container)))))

     ;; Function name belongs to the enclosing scope.
     ((member (treesit-node-type tsr-parent)
              '("function_declaration"
                "generator_function_declaration"))
      (car (tsr-scope-chain (treesit-node-parent tsr-parent))))

     ;; Function parameters.
     ((member (treesit-node-type tsr-parent)
              '("required_parameter" "optional_parameter"))
      (tsr-ancestor
       tsr-parent
       '("function_declaration" "function_expression"
         "arrow_function" "method_definition")))

     ;; Single-parameter arrow function.
     ((equal (treesit-node-type tsr-parent) "arrow_function")
      tsr-parent))))

(defun tsr-declarations (tsr-name tsr-scope tsr-nodes)
  "Find declarations named TSR-NAME in TSR-SCOPE in TSR-NODES."
  (seq-filter
   (lambda (tsr-node)
     (and (tsr-declaration-p tsr-node)
          (equal (treesit-node-text tsr-node) tsr-name)
          (tsr-same-node-p
           (tsr-declaration-scope tsr-node)
           tsr-scope)))
   tsr-nodes))

(defun tsr-resolve (tsr-node tsr-name tsr-nodes)
  "Resolve TSR-NODE to its declaration named TSR-NAME in TSR-NODES."
  (when (equal (treesit-node-text tsr-node) tsr-name)
    ;; Never guess if an unsupported declaration has the same name.
    (when (seq-some
           (lambda (tsr-n)
             (and (equal (treesit-node-text tsr-n) tsr-name)
                  (tsr-unsupported-declaration-p tsr-n)))
           tsr-nodes)
      (user-error "Unsupported declaration of %s" tsr-name))

    (let ((tsr-scopes (tsr-scope-chain tsr-node))
          tsr-found
          tsr-ambiguous)
      (while (and tsr-scopes
                  (not tsr-found)
                  (not tsr-ambiguous))
        (let ((tsr-matches
               (tsr-declarations
                tsr-name (car tsr-scopes) tsr-nodes)))
          (cond
           ((= (length tsr-matches) 1)
            (setq tsr-found (car tsr-matches)))
           ((> (length tsr-matches) 1)
            (setq tsr-ambiguous t))))
        (setq tsr-scopes (cdr tsr-scopes)))
      (cond
       (tsr-ambiguous :ambiguous)
       (tsr-found tsr-found)))))

(defun tsr-all-identifiers ()
  "Return all identifier nodes in the current buffer."
  (mapcar #'cdr
          (treesit-query-capture
           (treesit-buffer-root-node)
           '((identifier) @id))))

;;;###autoload
(defun tsr-rename ()
  "Rename a simple TypeScript/TSX symbol in the current buffer."
  (interactive)

  (unless (and (treesit-parser-list)
               (memq (treesit-language-at (point))
                     '(typescript tsx)))
    (user-error "Not a TypeScript/TSX Tree-sitter buffer"))

  (let* ((tsr-node
          (tsr-ancestor (treesit-node-at (point)) '("identifier")))
         (tsr-old (and tsr-node (treesit-node-text tsr-node)))
         (tsr-nodes (tsr-all-identifiers))
         (tsr-decl
          (and tsr-node
               (cond
                ;; Declaration itself is the target.
                ((tsr-declaration-p tsr-node)
                 tsr-node)

                ;; Unsupported declaration.
                ((tsr-unsupported-declaration-p tsr-node)
                 (user-error "Unsupported declaration"))

                ;; Reference: resolve it.
                (t (tsr-resolve tsr-node tsr-old tsr-nodes))))))

    (unless (and tsr-decl
                 (not (eq tsr-decl :ambiguous)))
      (user-error "Cannot safely resolve this symbol"))

    ;; Reject duplicate declarations in the same scope.
    (when (> (length
              (tsr-declarations
               tsr-old
               (tsr-declaration-scope tsr-decl)
               tsr-nodes))
             1)
      (user-error "Ambiguous declaration of %s" tsr-old))

    (let* ((tsr-refs
            (seq-filter
             (lambda (tsr-n)
               (let ((tsr-resolved
                      (tsr-resolve tsr-n tsr-old tsr-nodes)))
                 (and tsr-resolved
                      (not (eq tsr-resolved :ambiguous))
                      (tsr-same-node-p tsr-resolved tsr-decl))))
             tsr-nodes))
           (tsr-new
            (read-string
             (format "Rename %s to: " tsr-old) tsr-old)))

      (unless (string-match-p
               "\\`[[:alpha:]_$][[:alnum:]_$]*\\'" tsr-new)
        (user-error "Invalid identifier"))

      (when (equal tsr-old tsr-new)
        (user-error "Name unchanged"))

      ;; Conservative: reject a name already declared anywhere
      ;; in the current buffer.
      (when (seq-some
             (lambda (tsr-n)
               (and (not (tsr-same-node-p tsr-n tsr-decl))
                    (equal (treesit-node-text tsr-n) tsr-new)
                    (or (tsr-declaration-p tsr-n)
                        (tsr-unsupported-declaration-p tsr-n))))
             tsr-nodes)
        (user-error "A declaration named %s already exists" tsr-new))

      (unless (yes-or-no-p
               (format "Rename %d occurrence(s) of %s to %s? "
                       (length tsr-refs) tsr-old tsr-new))
        (user-error "Cancelled"))

      ;; Edit from bottom to top.
      (let ((tsr-ranges
             (sort
              (mapcar
               (lambda (tsr-n)
                 (cons (treesit-node-start tsr-n)
                       (treesit-node-end tsr-n)))
               tsr-refs)
              (lambda (tsr-a tsr-b)
                (> (car tsr-a) (car tsr-b))))))

        (atomic-change-group
          (dolist (tsr-range tsr-ranges)
            (goto-char (car tsr-range))
            (delete-region (car tsr-range) (cdr tsr-range))
            (insert tsr-new))))

      (message "Renamed %d occurrence(s)" (length tsr-refs)))))

(provide 'tsr)
;;; tsr.el ends here
