;;; init-evil.el --- EVIL(vim emulator) setup  -*- lexical-binding: t -*-

;;; Commentary:

;;; Code:

;; My frequently used commands are listed here

(evil-mode 1)

;; Store more undo history to prevent loss of data
(setq undo-limit 8000000
      undo-strong-limit 12000000
      undo-outer-limit 48000000)

;; {{ @see https://github.com/timcharper/evil-surround for tutorial
(my-run-with-idle-timer 2 #'global-evil-surround-mode)
(with-eval-after-load 'evil-surround
  (defun my-evil-surround-org-mode-hook-setup ()
    "Set up Evil Surround for Org."
    (add-to-list 'evil-surround-pairs-alist '(?\[ . ("[[" . "]]")))
    (add-to-list 'evil-surround-pairs-alist '(?= . ("=" . "=")) ))
  (add-hook 'org-mode-hook #'my-evil-surround-org-mode-hook-setup)
  (defun my-evil-surround-prog-mode-hook-setup ()
    "Set up surround shortcuts."
    (cond
     ((memq major-mode '(sh-mode))
      (add-to-list 'evil-surround-pairs-alist '(?$ . ("$(" . ")"))))
     (t
      (add-to-list 'evil-surround-pairs-alist '(?$ . ("${" . "}")))))

    (when (memq major-mode '(emacs-lisp-mode))
      (add-to-list 'evil-surround-pairs-alist '(?\( . ("( " . ")")))
      (add-to-list 'evil-surround-pairs-alist '(?` . ("`" . "'"))))

    (when (or (derived-mode-p 'js-mode)
              (memq major-mode '(typescript-mode web-mode)))
      (add-to-list 'evil-surround-pairs-alist '(?j . ("JSON.stringify(" . ")")))
      (add-to-list 'evil-surround-pairs-alist '(?> . ("(e) => " . "(e)"))))

    ;; generic
    (add-to-list 'evil-surround-pairs-alist '(?/ . ("/" . "/"))))
  (add-hook 'prog-mode-hook #'my-evil-surround-prog-mode-hook-setup))
;; }}

;; {{ For example, press `viW*`
(setq evil-visualstar/persistent t)
(my-run-with-idle-timer 2 #'global-evil-visualstar-mode)
;; }}

;; ffip-diff-mode (read only) evil setup
(defun my-ffip-diff-mode-hook-setup ()
  "Set up key bindings in diff."
  (evil-local-set-key 'normal "q" (lambda () (interactive) (quit-window t)))
  (evil-local-set-key 'normal (kbd "RET") #'ffip-diff-find-file)
  ;; "C-c C-a" is binding to `diff-apply-hunk' in `diff-mode'
  (evil-local-set-key 'normal "u" #'diff-undo)
  (evil-local-set-key 'normal "a" #'ffip-diff-apply-hunk)
  (evil-local-set-key 'normal "o" #'ffip-diff-find-file))
(add-hook 'ffip-diff-mode-hook #'my-ffip-diff-mode-hook-setup)

;; {{ define my own text objects, works on evil v1.0.9 using older method
;; @see http://stackoverflow.com/questions/18102004/emacs-evil-mode-how-to-create-a-new-text-object-to-select-words-with-any-non-sp
(defmacro my-evil-define-and-bind-text-object (key start-regex end-regex)
  "Define some text object with KEY START-REGEX END-REGEX."
  (let* ((inner-name (make-symbol "inner-name"))
         (outer-name (make-symbol "outer-name")))
    `(progn
       (evil-define-text-object ,inner-name (count &optional beg end type)
         (evil-select-paren ,start-regex ,end-regex beg end type count nil))
       (evil-define-text-object ,outer-name (count &optional beg end type)
         (evil-select-paren ,start-regex ,end-regex beg end type count t))
       (define-key evil-inner-text-objects-map ,key (quote ,inner-name))
       (define-key evil-outer-text-objects-map ,key (quote ,outer-name)))))

;; between equal signs
(my-evil-define-and-bind-text-object "=" "=" "=")
;; between pipe characters:
(my-evil-define-and-bind-text-object "|" "|" "|")
;; regular expression
(my-evil-define-and-bind-text-object "/" "/" "/")
;; trimmed line
(my-evil-define-and-bind-text-object "l" "^ *" " *$")
;; angular template
(my-evil-define-and-bind-text-object "r" "{{" "}}")
;; }}

;; {{ Nearby file path as Evil text objects.
;; vif: select filename (inner)
;; vaf: select full path (outer)
;;
;; Examples:
;;   /home/user/main.cpp
;;   "/home/user/main.cpp"
;;   open /home/user/main.cpp, please
;;   ../src/main.cpp
;;   C:\hello\world\test.exe
;;   https://google.com/
;;   https://google.com///
;;

(defun my-evil-path-not-path-char (ch)
  "Return non-nil if CH is a path token boundary."
  (or (null ch)
      (memq ch '(?\s ?\t ?\n ?\r
                     ?\" ?'
                     ?< ?>
                     ?\( ?\)
                     ?\[ ?\]
                     ?` ?{ ?}
                     ?= ?,
                     ?:
                     ?： ?， ?。 ?、 ?； ?“ ?” ?‘ ?’))))

(defun my-evil-path-is-separator-char (ch)
  "Return non-nil if CH is a path separator."
  (memq ch '(?/ ?\\)))

(defun my-evil-path--trim-end (begin end)
  "Remove trailing punctuation from region [BEGIN, END)."
  (while (and (> end begin)
              (memq (char-before end)
                    '(?, ?. ?\; ?。 ?， ?、 ?；)))
    (setq end (1- end)))
  end)

(defun my-evil-path--expand-scheme (begin)
  "If BEGIN is preceded by a scheme, expand BEGIN to include it.
Return the new BEGIN."
  (save-excursion
    (goto-char begin)
    (let ((p begin))
      (when (and (> p (point-min))
                 (eq (char-before p) ?:)
                 (memq (char-after p) '(?/ ?\\)))
        (let ((q (1- p)))
          (while (and (> q (point-min))
                      (let ((c (char-before q)))
                        (or (and (>= c ?a) (<= c ?z))
                            (and (>= c ?A) (<= c ?Z)))))
            (setq q (1- q)))
          (when (< q (1- p))
            (setq p q))))
      p)))

(defun my-evil-path--candidate-from-token (begin end)
  "Extract a path candidate from token [BEGIN, END).

Return (PATH-BEGIN FILENAME-BEGIN FILENAME-END PATH-END).
All positions use exclusive END convention.

Return nil if the token does not contain a valid path."
  (let* ((path-end (my-evil-path--trim-end begin end))
         (last-separator nil)
         (pos begin))

    ;; Find the last path separator.
    (while (< pos path-end)
      (when (my-evil-path-is-separator-char
             (char-after pos))
        (setq last-separator pos))
      (setq pos (1+ pos)))

    (when last-separator
      (let* ((trailing-separator
              (= (1+ last-separator) path-end))
             (filename-end
              (if trailing-separator
                  last-separator
                path-end))
             (filename-separator
              (if trailing-separator
                  ;; Find the separator before trailing separators.
                  (let ((p (1- last-separator)))
                    (while (and (>= p begin)
                                (not (my-evil-path-is-separator-char
                                      (char-after p))))
                      (setq p (1- p)))
                    (and (>= p begin) p))
                last-separator))
             (filename-begin
              (and filename-separator
                   (1+ filename-separator)))
             (real-begin
              (my-evil-path--expand-scheme begin)))

        ;; A valid path must contain a non-empty filename.
        (when (and filename-begin
                   (< filename-begin filename-end))
          (list real-begin
                filename-begin
                filename-end
                path-end))))))

(defun my-evil-path--distance (pos begin end)
  "Calculate distance from POS to interval [BEGIN, END)."
  (cond
   ((< pos begin)
    (- begin pos))
   ((>= pos end)
    (- pos end))
   (t
    0)))

(defun my-evil-path-extract-region ()
  "Find the nearest file path around point.

Return (PATH-BEGIN FILENAME-BEGIN FILENAME-END PATH-END).
All positions use [BEGIN, END) convention.

Return nil if no path is found."
  (let ((origin (point))
        best
        best-distance)

    (save-excursion
      (goto-char (point-min))

      ;; Scan the buffer token by token.
      (while (< (point) (point-max))
        (if (my-evil-path-not-path-char (char-after))
            ;; Skip token boundaries.
            (forward-char 1)

          ;; Beginning of a token.
          (let ((token-begin (point)))

            ;; Move to the end of this token.
            (while (and (< (point) (point-max))
                        (not (my-evil-path-not-path-char
                              (char-after))))
              (forward-char 1))

            ;; Extract candidate.
            (let ((candidate
                   (my-evil-path--candidate-from-token
                    token-begin
                    (point))))

              (when candidate
                (let ((distance
                       (my-evil-path--distance
                        origin
                        (nth 0 candidate)
                        (nth 3 candidate))))

                  ;; Keep the nearest path.
                  ;; On equal distance, prefer the earlier path.
                  (when (or (null best-distance)
                            (< distance best-distance))
                    (setq best candidate
                          best-distance distance))))))))

      best)))

(evil-define-text-object my-evil-path-inner-text-object
  (&optional count begin end type)
  "Select the filename of the nearest path."
  :type exclusive

  (let ((selected-region (my-evil-path-extract-region)))
    (when selected-region
      (evil-range
       (nth 1 selected-region)
       (nth 2 selected-region)
       type
       :expanded t))))

(evil-define-text-object my-evil-path-outer-text-object
  (&optional count begin end type)
  "Select the complete nearest path."
  :type exclusive

  (let ((selected-region (my-evil-path-extract-region)))
    (when selected-region
      (evil-range
       (nth 0 selected-region)
       (nth 3 selected-region)
       type
       :expanded t))))

(define-key evil-inner-text-objects-map "f" #'my-evil-path-inner-text-object)
(define-key evil-outer-text-objects-map "f" #'my-evil-path-outer-text-object)
;; }}

;; {{ paren range text object
(defun my-evil-paren-range (count beg end type inclusive)
  "Get minimum range of paren text object.
COUNT BEG END TYPE INCLUSIVE is used."
  (let ((parens '("()" "[]" "{}" "<>"))
        (pos (point))
        found-range)
    (dolist (p parens)
      (let ((range
             (condition-case nil
                 (let ((c1 (aref p 0))
                       (c2 (aref p 1)))
                   (if (eq c1 c2)
                       (evil-select-quote c1 beg end type count inclusive)
                     (evil-select-paren c1 c2 beg end type count inclusive)))
               (error nil))))
        (when (and range
                   (<= (nth 0 range) pos)
                   (< pos (nth 1 range)))
          (when (or (null found-range)
                    (< (- (nth 1 range) (nth 0 range))
                       (- (nth 1 found-range) (nth 0 found-range))))
            (setq found-range range)))))
    found-range))

(evil-define-text-object my-evil-a-paren (count &optional beg end type)
  "Select a paren."
  :extend-selection t
  (my-evil-paren-range count beg end type t))

(evil-define-text-object my-evil-inner-paren (count &optional beg end type)
  "Select 'inner' paren."
  :extend-selection nil
  (my-evil-paren-range count beg end type nil))

(define-key evil-inner-text-objects-map "g" #'my-evil-inner-paren)
(define-key evil-outer-text-objects-map "g" #'my-evil-a-paren)
;; }}


;; {{ https://github.com/syl20bnr/evil-escape
(setq-default evil-escape-delay 0.3)
(setq evil-escape-excluded-major-modes '(dired-mode))
(setq-default evil-escape-key-sequence "kj")
;; disable evil-escape when input method is on
(evil-escape-mode 1)
;; }}


;; Move back the cursor one position when exiting insert mode
(setq evil-move-cursor-back t)

(define-key evil-normal-state-map "gh" 'beginning-of-defun)

;; As a general rule, mode specific evil leader keys started
;; with upper cased character or 'g' or special character except "=" and "-"
(evil-declare-key 'normal org-mode-map
  "gh" 'outline-up-heading
  "gl" 'org-latex-preview
  "$" 'org-end-of-line ; smarter behavior on headlines etc.
  "^" 'org-beginning-of-line ; ditto
  "<" 'org-do-promote
  ">" 'org-do-demote
  (kbd "TAB") #'org-cycle)

(evil-declare-key 'normal markdown-mode-map
  "gh" 'outline-up-heading
  (kbd "TAB") #'markdown-cycle)

;; {{ specify major mode uses Evil (vim) NORMAL state or EMACS original state.
;; You may delete this setup to use Evil NORMAL state always.
(defvar my-initial-evil-state-per-major-mode
  '((minibuffer-inactive-mode . emacs)
    (calendar-mode . emacs)
    (special-mode . emacs)
    (Info-mode . emacs)
    (term-mode . emacs)
    (sdcv-mode . emacs)
    (anaconda-nav-mode . emacs)
    (log-edit-mode . emacs)
    (vc-log-edit-mode . emacs)
    (magit-log-edit-mode . emacs)
    (erc-mode . emacs)
    (diff-mode . emacs)
    (ffip-diff-mode . normal)
    (neotree-mode . emacs)
    (gud-mode . emacs)
    (help-mode . emacs)
    (eshell-mode . emacs)
    (shell-mode . emacs)
    (agent-shell-mode . emacs)
    (vterm-mode . emacs)
    (xref--xref-buffer-mode . emacs)
    (epa-key-list-mode . emacs)
    (fundamental-mode . emacs)
    (woman-mode . emacs)
    (sr-mode . emacs)
    (profiler-report-mode . emacs)
    (dired-mode . emacs)
    (compilation-mode . emacs)
    (speedbar-mode . emacs)
    (ffip-file-mode . emacs)
    (messages-buffer-mode . normal)
    (grep-mode . normal)
    (js2-error-buffer-mode . emacs))
  "Initial evil state per major mode.")
;; }}

(defvar my-initial-evil-state-per-buffer-name
  '(("\\*AI " . emacs))
  "Default evil state per buffer name.")

;; I prefer Emacs way after pressing ":" in evil-mode
(define-key evil-ex-completion-map (kbd "C-a") #'move-beginning-of-line)
(define-key evil-ex-completion-map (kbd "C-b") #'backward-char)
(define-key evil-ex-completion-map (kbd "M-p") #'previous-complete-history-element)
(define-key evil-ex-completion-map (kbd "M-n") #'next-complete-history-element)

(define-key evil-normal-state-map "Y" (kbd "y$"))
(define-key evil-normal-state-map "go" #'goto-char)
(define-key evil-normal-state-map (kbd "C-]") #'fastctags-nav-find-tag-at-point)
(define-key evil-visual-state-map (kbd "C-]") #'fastctags-nav-find-tag-at-point)
(define-key evil-insert-state-map (kbd "C-x C-n") #'evil-complete-next-line)
(define-key evil-insert-state-map (kbd "C-x C-p") #'evil-complete-previous-line)
(define-key evil-insert-state-map (kbd "C-]") #'aya-expand)

(defun my-rjsx-jump-tag ()
  "Wrapper of `rjsx-jump-tag'."
  (when (string-match "</?>" (string-trim (evilmi-sdk-curline)))
    (when (functionp #'rjsx-jump-tag)
      (rjsx-jump-tag))))

(with-eval-after-load 'rjsx-mode
  (my-ensure 'evil-matchit)
  (when (functionp #'evilmi-add-one-plugin-rule)
    (evilmi-add-one-plugin-rule #'rjsx-mode #'my-rjsx-jump-tag)))

;; I learn this trick from ReneFroger, need latest expand-region
;; @see https://github.com/redguardtoo/evil-matchit/issues/38
(define-key evil-visual-state-map (kbd "v") #'er/expand-region)
(define-key evil-insert-state-map (kbd "C-e") #'move-end-of-line)
(define-key evil-insert-state-map (kbd "C-k") #'kill-line)
(define-key evil-insert-state-map (kbd "M-j") #'yas-expand)
(define-key evil-emacs-state-map (kbd "M-j") #'yas-expand)

(local-require 'general)
(general-evil-setup t)

;; {{
(evil-define-text-object my-evil-a-statement (count &optional beg end type)
  "Select a statement."
  (list (my-skip-white-space (line-beginning-position) 1)
        (line-end-position)))

(evil-define-text-object my-evil-inner-statement (count &optional beg end type)
  "Select inner statement."
  (let* ((b (my-skip-white-space (line-beginning-position) 1))
         (e (line-end-position)))
    (list (save-excursion
            (goto-char b)
            (while (and (< (point) e) (not (eq (following-char) 61)))
              (forward-char))
            (cond
             ((eq (point) e)
              b)
             (t
              ;; skip '=' at point
              (goto-char (my-skip-white-space (1+ (point)) 1))
              (point))))
          (cond
           ((eq (char-before e) 59) ; ";"
            (my-skip-white-space (1- e) -1))
           (t
            e)))))

(define-key evil-outer-text-objects-map "v" #'my-evil-a-statement)
(define-key evil-inner-text-objects-map "v" #'my-evil-inner-statement)
;; }}

;; {{ I select string inside single quote frequently
(defun my-text-obj-similar-font (count beg end type inclusive)
  "Get maximum range of single or double quote text object.
COUNT, BEG, END, TYPE is used.  If INCLUSIVE is t, the text object is inclusive."
  (ignore count beg end type)
  (let* ((range (my-create-range inclusive)))
    (evil-range (car range) (cdr range) inclusive)))

(evil-define-text-object my-evil-a-single-or-double-quote (count &optional beg end type)
  "Select a single-quoted expression."
  :extend-selection t
  (my-text-obj-similar-font count beg end type t))

(evil-define-text-object my-evil-inner-single-or-double-quote (count &optional beg end type)
  "Select 'inner' single-quoted expression."
  :extend-selection nil
  (my-text-obj-similar-font count beg end type nil))

(define-key evil-outer-text-objects-map "i" #'my-evil-a-single-or-double-quote)
(define-key evil-inner-text-objects-map "i" #'my-evil-inner-single-or-double-quote)
;; }}

;; {{ use `,` as leader key
(general-create-definer my-comma-leader-def
  :prefix ","
  :states '(normal visual))

(my-comma-leader-def
  "," 'evilnc-comment-operator
  "/" 'my-toggle-input-method
  "bf" 'beginning-of-defun
  "bu" 'backward-up-list
  "ef" 'end-of-defun
  "m" 'evil-set-marker
  "em" 'shellcop-erase-buffer
  "eb" 'eval-buffer
  "ee" 'eval-expression
  "aa" 'copy-to-x-clipboard ; used frequently
  "aw" 'ace-swap-window
  "af" 'ace-maximize-window
  "ac" 'aya-create
  "ae" 'my-aya-expand
  "ah" 'my-aya-expand-from-history
  "ad" 'aya-delete-from-history
  "pp" 'paste-from-x-clipboard ; used frequently
  "xg" 'magit-status
  "xp" 'magit-dispatch
  "xd" 'magit-file-dispatch
  "sb" 'my-current-string-beginning
  "se" 'my-current-string-end
  "su" 'vundo
  "kc" 'my-kill-ring-to-clipboard
  "fn" 'cp-filename-of-current-buffer
  "fc" 'cp-filename-and-content-of-current-buffer
  "fp" 'cp-fullpath-of-current-buffer
  "fw" 'my-single-window-and-toggle-follow-mode
  "rp" 'cp-root-relative-path-of-current-buffer
  "dj" 'dired-jump ;; open the dired from current file
  "xo" 'ace-window
  "ff" 'my-toggle-full-window ;; I use WIN+F in i3
  "ip" 'find-file-in-project
  "tt" 'find-file-in-current-directory
  "jj" 'find-file-in-project-at-point
  "kk" 'find-file-in-project-by-selected
  "kn" 'find-file-with-similar-name ; ffip v5.3.1
  "kd" 'find-directory-in-project-by-selected
  "k/" 'find-file-other-window
  "hf" 'find-function
  "hh" 'hs-toggle-hiding ; hide&show code block
  "tr" 'my-cleanup-buffer-safe
  "tff" 'toggle-frame-fullscreen
  "tfm" 'toggle-frame-maximized
  "ci" 'evilnc-comment-or-uncomment-lines
  "cl" 'evilnc-quick-comment-or-uncomment-to-the-line
  "cc" 'evilnc-copy-and-comment-lines
  "cp" 'my-evilnc-comment-or-uncomment-paragraphs
  "ct" 'evilnc-comment-or-uncomment-html-tag ; evil-nerd-commenter v3.3.0 required
  "ic" 'my-imenu-comments
  ;; {{ window move
  "wh" 'evil-window-left
  "wl" 'evil-window-right
  "wk" 'evil-window-up
  "wj" 'evil-window-down
  ;; }}
  "rv" 'my-rename-thing-at-point
  "ag" 'ast-grep-rewrite
  "as" 'ast-grep-search
  "nm" 'js2hl-add-namespace-to-thing-at-point
  "rb" 'evilmr-replace-in-buffer
  "rt" 'fastctags-nav-recent-tag
  "ft" 'fastctags-nav-find-tag
  "yy" 'my-browse-kill-ring
  "gf" 'my-git-find-file ; find file
  "gg" 'my-git-grep ; quickest grep should be easy to press
  "gd" 'ffip-show-diff-by-description ;find-file-in-project 5.3.0+
  "vv" 'evil-goto-definition ; frequently used
  "sh" 'my-select-from-search-text-history
  "runjs" 'run-js
  "runpy" 'run-python
  "jsr" 'js-comint-send-region
  "jsb" 'my-js-clear-send-buffer
  "bb" 'my-switch-to-previous-buffer
  "kb" 'kill-buffer-and-window
  "bk" 'kill-buffer-and-window
  "ii" 'consult-imenu
  ;; @see https://github.com/pidu/git-timemachine
  ;; p: previous; n: next; w:hash; W:complete hash; g:nth version; q:quit
  "tm" 'my-git-timemachine
  ;; toggle overview,  @see http://emacs.wordpress.com/2007/01/16/quick-and-dirty-code-folding/
  "op" 'compile
  "c$" 'org-archive-subtree ; `C-c $'
  ;; org-do-demote/org-do-premote support selected region
  "c<" 'org-do-promote ; `C-c C-<'
  "c>" 'org-do-demote ; `C-c C->'
  "cxi" 'org-clock-in ; `C-c C-x C-i'
  "cxo" 'org-clock-out ; `C-c C-x C-o'
  "cxr" 'org-clock-report ; `C-c C-x C-r'
  "qq" 'fastctags-grep
  "dd" 'fastctags-grep-current-directory
  "dc" 'my-grep-pinyin-in-current-directory
  "dg" 'my-grep-pinyin-in-project
  "rr" 'my-recentf
  "da" 'diff-lisp-mark-selected-text-as-a
  "db" 'diff-lisp-diff-a-and-b
  "di" 'evilmi-delete-items
  "si" 'evilmi-select-items
  "jp" 'my-print-json-path
  ;; {{ @see http://ergoemacs.org/emacs/emacs_pinky_2020.html
  ;; `keyfreq-show' proved sub-window operations happen most.
  "x0" 'delete-window
  "x1" 'delete-other-windows
  "x2" 'split-window-vertically
  "x3" 'split-window-horizontally
  "s0" 'delete-window
  "s1" 'delete-other-windows
  "s2" 'split-window-vertically
  "s3" 'split-window-horizontally
  "oo" 'delete-other-windows
  ;; }}
  "cr" 'my-windows-setup
  "uu" 'my-transient-winner-undo
  "fr" 'cmd-rewind-resume
  "vr" 'vertico-repeat
  "ss" '(lambda () (interactive) (consult-line (my-selected-str t)))
  "sf" 'shellcop-search-in-shell-buffer-of-other-window
  "fb" 'my-spell-check-buffer
  "fe" 'flyspell-goto-next-error
  "fa" 'flyspell-auto-correct-word
  "og" 'org-agenda

  "otl" 'org-toggle-link-display
  "ar" 'align-regexp
  "wrn" 'httpd-restart-now
  "wrd" 'httpd-restart-at-default-directory
  "0" 'winum-select-window-0-or-10
  "1" 'winum-select-window-1
  "2" 'winum-select-window-2
  "3" 'winum-select-window-3
  "4" 'winum-select-window-4
  "5" 'winum-select-window-5
  "6" 'winum-select-window-6
  "7" 'winum-select-window-7
  "8" 'winum-select-window-8
  "9" 'winum-select-window-9
  "xm" 'execute-extended-command
  "xx" 'er/expand-region
  "xb" 'consult-buffer
  "xf" 'find-file
  "x/" 'find-file-other-window
  "xh" 'mark-whole-buffer
  "xk" 'kill-buffer
  "xs" 'save-buffer
  "xz" 'my-switch-to-shell
  "vf" 'my-vc-rename-file-and-buffer
  "vc" 'my-vc-copy-file-and-rename-buffer
  "xv" 'vc-next-action ; 'C-x v v' in original
  "va" 'git-add-current-file
  "vk" 'git-checkout-current-file
  "vg" 'vc-annotate ; 'C-x v g' in original
  "vm" 'vc-msg-show
  "v=" 'git-gutter:popup-hunk
  "yp" 'cliphist-paste-item
  "yu" 'cliphist-select-item
  "ih" 'my-git-goto-gutter
  "ww" 'my-narrow-or-widen-dwim
  "wf" 'popup-which-function)
;; }}

;; {{ Use `SPC` as leader key
;; all keywords arguments are still supported
(general-create-definer my-space-leader-def
  :prefix "SPC"
  :states '(normal visual))

;; Please check "init-ediff.el" which contains `my-space-leader-def' code too
(my-space-leader-def
  "n" (lambda ()
        (interactive)
        (if (derived-mode-p 'diff-mode) (my-search-next-diff-hunk)
          (my-search-next-merge-conflict)))
  "p" (lambda ()
        (interactive)
        (if (derived-mode-p 'diff-mode) (my-search-prev-diff-hunk)
          (my-search-prev-merge-conflict)))
  "dd" 'pwd
  "mf" 'mark-defun
  "xc" 'save-buffers-kill-terminal ; not used frequently
  "ss" 'wg-create-workgroup ; save windows layout
  "sc" 'shell-command
  "ll" 'wg-open-workgroup ; load windows layout

  "jj" 'scroll-other-window
  "kk" 'scroll-other-window-up
  "hh" 'my-random-favorite-color-theme
  "lt" 'my-load-theme
  "yy" (lambda ()
         (interactive)
         (cond
          ((display-graphic-p)
           (call-interactively #'my-hydra-zoom/body))
          (t
           (message "#'my-hydra-zoom/body only usable in GUI emacs."))))
  "ii" 'my-toggle-indentation
  "g" 'my-hydra-git/body)

;; {{ Use `;` as leader key, for searching something
(general-create-definer my-semicolon-leader-def
  :prefix ";"
  :states '(normal visual))

(my-semicolon-leader-def
  ;; Search character(s) at the beginning of word
  ;; See https://github.com/abo-abo/avy/issues/70
  ;; You can change the avy font-face in ~/.custom.el:
  ;;  (with-eval-after-load 'avy
  ;;    (set-face-attribute 'avy-lead-face-0 nil :foreground "black")
  ;;    (set-face-attribute 'avy-lead-face-0 nil :background "#f86bf3"))
  ";" 'ace-pinyin-jump-char-2
  "w" 'mybigword-big-words-in-current-window
  "s" 'avy-goto-word-or-subword-1
  "a" 'avy-goto-char-timer
  "db" 'my-dict-complete-definition ; details
  "dt" 'my-dict-simple-definition ; summary
  "dd" 'my-lookup-dict-org
  "mm" 'my-lookup-doc-in-man
  "gh" 'my-browser-hacker-search ; code search in all engines with firefox
  )
;; }}

;; {{ remember what we searched
;; http://emacs.stackexchange.com/questions/24099/how-to-yank-text-to-search-command-after-in-evil-mode/
(defvar my-search-text-history nil "List of text I searched.")
(defun my-select-from-search-text-history ()
  "My select the history of text searching."
  (interactive)
  (let* ((selected (completing-read "Search text history:" my-search-text-history)))
    (when selected
      (my-copy-yank-str selected)
      (message "%s => clipboard & yank ring" selected))))

(defun my-cc-isearch-string (&rest args)
  "Add `isearch-string' into history with ARGS."
  (ignore args)
  (when (and isearch-string
             (>= (length isearch-string) 3))
    (setq my-search-text-history
          (cons isearch-string
                (delete isearch-string my-search-text-history)))
    (when (> (length my-search-text-history) 100)
      (setcdr (nthcdr 99 my-search-text-history) nil))))
(advice-add 'evil-search-incrementally :after #'my-cc-isearch-string)
(advice-add 'evil-search-word :after #'my-cc-isearch-string)
(advice-add 'evil-visualstar/begin-search :after #'my-cc-isearch-string)
;; }}

;; {{ change modeline color by evil&ime state
(defconst my-default-color (cons (face-background 'mode-line)
                                 (face-foreground 'mode-line)))

(defun my-show-evil-state ()
  "Change modeline color to notify user evil current state."
  (let ((color (cond
                ((minibufferp)
                 my-default-color)
                (current-input-method
                 '("#e80074" . "#ffffff"))
                ((evil-insert-state-p)
                 '("#e80000" . "#ffffff"))
                ((evil-emacs-state-p)
                 '("#444488" . "#ffffff"))
                ((buffer-modified-p)
                 '("#006fa0" . "#ffffff"))
                (t
                 my-default-color))))
    (unless (equal (face-background 'mode-line) (car color))
      (set-face-background 'mode-line (car color)))
    (unless (equal (face-foreground 'mode-line) (cdr color))
      (set-face-foreground 'mode-line (cdr color)))))
(add-hook 'post-command-hook #'my-show-evil-state)
;; }}

;; {{ evil-nerd-commenter
(my-run-with-idle-timer 2 #'evilnc-default-hotkeys)
(define-key evil-motion-state-map "gc" 'evilnc-comment-operator) ; same as doom-emacs
(define-key evil-motion-state-map "gb" 'evilnc-copy-and-comment-operator)
(define-key evil-motion-state-map "gy" 'evilnc-yank-and-comment-operator)

(defun my-current-line-html-p (paragraph-region)
  "Test if current line in PARAGRAPH-REGION is html."
  (let* ((line (buffer-substring-no-properties (line-beginning-position)
                                               (line-end-position)))
         (re (format "^[ \t]*\\(%s\\)?[ \t]*</?[a-zA-Z]+"
                     (regexp-quote (evilnc-html-comment-start)))))
    ;; current paragraph does contain html tag
    (and (>= (point) (car paragraph-region))
         (string-match re line))))

(defun my-evilnc-comment-or-uncomment-paragraphs (&optional num)
  "Comment or uncomment NUM paragraphs which might contain html tags."
  (interactive "p")
  (my-ensure 'evil-nerd-commenter)
  (let* ((paragraph-region (evilnc--get-one-paragraph-region))
         (html-p (ignore-errors
                   (or (save-excursion
                         (sgml-skip-tag-backward 1)
                         (my-current-line-html-p paragraph-region))
                       (save-excursion
                         (sgml-skip-tag-forward 1)
                         (my-current-line-html-p paragraph-region))))))
    (if html-p (evilnc-comment-or-uncomment-html-paragraphs num)
      (evilnc-comment-or-uncomment-paragraphs num))))

(defun my-imenu-comments ()
  "Imenu display comments."
  (interactive)
  (when (fboundp 'evilnc-imenu-create-index-function)
    (let* ((imenu-create-index-function 'evilnc-imenu-create-index-function))
      (consult-imenu))))
;; }}

;; {{ `evil-matchit'
(my-run-with-idle-timer 2 #'global-evil-matchit-mode)
;; }}

;; {{ evil-exchange
;; press gx twice to exchange, gX to cancel
;; change default key bindings (if you want) HERE
;; (setq evil-exchange-key (kbd "zx"))
(my-run-with-idle-timer 4 #'evil-exchange-install)
;; }}

;; {{ @see https://github.com/syl20bnr/spacemacs/blob/master/doc/DOCUMENTATION.org#replacing-text-with-iedit
;; same keybindings as spacemacs:
;;  - Start `iedit-mode' by `evil-iedit-state/iedit-mode'
;;  - "TAB" to toggle current occurrence
;;  - "n" next, "N" previous (obviously we use "p" for yank)
;;  - "gg" the first occurrence, "G" the last occurrence
;;  - Please note ";;" or `avy-goto-char-timer' is also useful
;; }}

;; {{ Evil’s f/F/t/T command can search PinYin ,
(my-run-with-idle-timer 4 #'evil-find-char-pinyin-mode)
;; }}

;; press ",xx" to expand region
;; then press "char" to contract, "x" to expand
(with-eval-after-load 'evil

  ;; replace undo-tree with undo-fu
  ;; @see https://github.com/emacs-evil/evil/issues/1074
  (setq evil-undo-system 'undo-redo)
  (define-key evil-normal-state-map "u" #'undo-fu-only-undo)
  (define-key evil-normal-state-map (kbd "C-r") #'undo-fu-only-redo)
  ;; @see https://www.reddit.com/r/emacs/comments/12arjtn/my_basic_keybinding_setup_for_emacs_with_evilmode/
  (define-key evil-normal-state-map "U" 'undo-fu-only-redo)

  ;; initial evil state per major mode
  (dolist (p my-initial-evil-state-per-major-mode)
    (evil-set-initial-state (car p) (cdr p)))

  (dolist (p my-initial-evil-state-per-buffer-name)
    (push p evil-buffer-regexps))

  ;; evil re-assign "M-." to `evil-repeat-pop-next' which I don't use actually.
  ;; Restore "M-." to original binding command
  (define-key evil-normal-state-map (kbd "M-.") #'xref-find-definitions)
  (setq expand-region-contract-fast-key "z")
  ;; @see https://bitbucket.org/lyro/evil/issue/360/possible-evil-search-symbol-forward
  ;; evil 1.0.8 search word instead of symbol
  (setq evil-symbol-word-search t)

  ;; don't add replaced text to `kill-ring'
  (setq evil-kill-on-visual-paste nil)

  ;; @see https://emacs.stackexchange.com/questions/9583/how-to-treat-underscore-as-part-of-the-word
  ;; uncomment below line to make "dw" has exact same behavior in evil as as in vim
  ;; (defalias #'forward-evil-word #'forward-evil-symbol)

  ;; @see https://bitbucket.org/lyro/evil/issue/511/let-certain-minor-modes-key-bindings
  (defmacro adjust-major-mode-keymap-with-evil (m &optional r)
    `(with-eval-after-load (quote ,(if r r m))
       (evil-make-overriding-map ,(intern (concat m "-mode-map")) 'normal)
       ;; force update evil keymaps after git-timemachine-mode loaded
       (add-hook (quote ,(intern (concat m "-mode-hook"))) #'evil-normalize-keymaps)))

  (adjust-major-mode-keymap-with-evil "git-timemachine")

  ;; @see https://bitbucket.org/lyro/evil/issue/342/evil-default-cursor-setting-should-default
  ;; Cursor is always black because of evil.
  ;; Here is the workaround
  (setq evil-default-cursor t))


;; {{ per major-mode setup
(with-eval-after-load 'js2-mode
  (general-create-definer my-javascript-leader-def
    :prefix "SPC"
    :non-normal-prefix "M-SPC"
    :states '(normal motion insert emacs)
    :keymaps 'js2-mode-map)

  (my-javascript-leader-def
   "de" 'js2-display-error-list
   "nn" 'js2-next-error
   "te" 'js2-mode-toggle-element
   "tf" 'js2-mode-toggle-hide-functions))

(with-eval-after-load 'org-mode
  (general-create-definer my-org-leader-def
    :prefix ";"
    :non-normal-prefix "M-;"
    :states '(normal motion visual)
    :keymaps 'org-mode-map)

  (my-org-leader-def
   "f" 'my-navigate-in-pdf
   "g" 'my-open-pdf-goto-page))
;; }}


;; {{ my personal evil optimization which need be manually enabled.
(defun my-evil-ex-command-completion-at-point ()
  "Completion function for ex command history."
  (let* ((start (minibuffer-prompt-end))
         (end (point)))
    ;; ex cmd like "%s" might be regarded as string format option
    (when (string= (buffer-substring-no-properties start (1+ start)) "%")
      (setq start (1+ start)))
    (list start end evil-ex-history)))

(defun my-search-evil-ex-history ()
  "Search `evil-ex-history' to complete ex command."
  (interactive)
  (let (after-change-functions
        (completion-styles '(substring))
        (completion-at-point-functions '(my-evil-ex-command-completion-at-point)))
    (completion-at-point)
    (remove-text-properties (minibuffer-prompt-end) (point-max) '(face nil evil))))

(defun my-optimize-evil ()
  "I prefer mixed Emacs&Vi style.  Run this function in \"~/.custom.el\"."
  (with-eval-after-load 'evil
    ;; TAB key still triggers `evil-ex-completion'.
    (define-key evil-ex-completion-map (kbd "C-d") #'delete-char)

    ;; use `my-search-evil-ex-history' to replace `evil-ex-command-window'
    (define-key evil-ex-completion-map (kbd "C-f") #'forward-char)
    (define-key evil-ex-completion-map (kbd "C-s") #'evil-ex-command-window)
    ;; I use Emacs in terminal which may not support keybinding "C-r" or "M-n"
    (define-key evil-ex-completion-map (kbd "C-r") #'my-search-evil-ex-history)
    (define-key evil-ex-completion-map (kbd "M-n") #'my-search-evil-ex-history)))
;; }}

;; @see https://github.com/redguardtoo/emacs.d/issues/955
;; `evil-paste-after' => `current-kill' => `interprogram-paste-function'=> `gui-selection-value'
;; `gui-selection-value' returns clipboard text from CLIPBOARD or "PRIMARY" which is
;; also controlled by `select-enable-clipboard' and `select-enable-primary'.
;; Please note `evil-visual-update-x-selection' automatically updates PRIMARY clipboard with
;; visual selection.
;; I set `my-evil-enable-visual-update-x-selection' to nil to avoid all those extra "features".
(defvar my-evil-enable-visual-update-x-selection nil
  "Automatically copy the selected text into evil register.
I'm not sure this is good idea.")
(defun my-evil-visual-update-x-selection-hack (orig-func &rest args)
  "Update x selection clipboard with ORIG-FUNC and ARGS."
  (when my-evil-enable-visual-update-x-selection
    (apply orig-func args)))
(advice-add 'evil-visual-update-x-selection :around #'my-evil-visual-update-x-selection-hack)

;; {{ Structured Navigation and Editing using treesit
(define-key evil-normal-state-map (kbd "H") #'combobulate-navigate-previous)
(define-key evil-normal-state-map (kbd "L") #'combobulate-navigate-next)
(define-key evil-normal-state-map (kbd "M") #'combobulate-navigate-up)
;; }}

(provide 'init-evil)
;;; init-evil.el ends here
