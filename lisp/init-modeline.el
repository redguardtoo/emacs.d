;;; init-modeline.el --- mode line (status bar at bottom)  -*- lexical-binding: t -*-

;;; Commentary:

;;; Code:

;; @see http://emacs-fu.blogspot.com/2011/08/customizing-mode-line.html
;; @see http://www.delorie.com/gnu/docs/elisp-manual-21/elisp_360.html
;; use setq-default to set it for /all/ modes
(defvar my-extra-mode-line-info '()
  "Extra info displayed at the end of the mode line.")

(defvar display-time-default-load-average)
(defvar display-time-mail-function)

(defvar my-mode-line-coding-cache (make-hash-table :test #'eq))

(defun my-mode-line-coding-string ()
  "Return encoding in mode line."
  (let ((cs buffer-file-coding-system))
    (or (gethash cs my-mode-line-coding-cache)
        (puthash cs
                 (let ((sys (coding-system-plist cs)))
                   (format " %s "
                           (if (memq (plist-get sys :category)
                                     '(coding-category-undecided coding-category-utf-8))
                               "UTF-8"
                             (upcase (symbol-name (plist-get sys :name))))))
                 my-mode-line-coding-cache))))

(setq-default
 mode-line-format
 '("%b" ;; the buffer name

   " (%l,%C) "

   "["

   ;; major mode
   mode-name

   mode-line-process

   ;; buffer file encoding
   (:eval (my-mode-line-coding-string))

   (:eval (propertize (concat (if overwrite-mode "O" "I")
                              (and (buffer-modified-p) "M")
                              (and buffer-read-only "R"))
                      'face
                      'font-lock-keyword-face))

   "] "

   ;; `org-timer-set-timer' uses it
   mode-line-misc-info

   my-extra-mode-line-info

   mode-line-end-spaces))

(with-eval-after-load 'time
  ;; Donot show system load in mode line
  (setq display-time-default-load-average nil)
  ;; By default, the file in environment variable MAIL is checked
  ;; It's "/var/mail/my-username"
  ;; I set `display-time-mail-function' to display NO mail notification in mode line
  (setq display-time-mail-function (lambda () nil)))

(provide 'init-modeline)
;;; init-modeline.el ends here
