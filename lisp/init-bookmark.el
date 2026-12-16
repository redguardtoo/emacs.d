;;; init-bookmark.el ---  bookmark setup -*- lexical-binding: t -*-

;;; Commentary:

;;; Code:

(defun my-bookmark-set ()
  "Set and save bookmark.
If bookmark with same file name already exists, override it quietly."
  (interactive)
  (my-ensure 'bookmark)
  (bookmark-maybe-load-default-file)

  (let* ((filename (cond
                    ((eq major-mode 'eww-mode)
                     (eww-current-url))
                    (t
                     (and buffer-file-name
                          (expand-file-name buffer-file-name)))))
         existing-bookmark)
    (when (setq existing-bookmark
                (cl-find-if (lambda (b)
                              (let* ((f (cdr (assoc 'filename (cdr b)))))
                                (when (and f (file-exists-p f))
                                  (setq f (expand-file-name f)))
                                (when (and f filename)
                                  (string= f filename))))
                            bookmark-alist))
      ;; extract name of existing bookmark
      (setq existing-bookmark (car existing-bookmark)))
    (bookmark-set existing-bookmark)

    ;; save bookmark now
    (bookmark-save)

    (when existing-bookmark
      (message "Saved into existing bookmark \"%s\"" existing-bookmark))))

(defun my-bookmark-goto ()
  "Open ANY bookmark."
  (interactive)
  (my-ensure 'bookmark)
  (bookmark-maybe-load-default-file)
  ;; do the real thing
  (let* ((cands (delq nil (mapcar #'my-build-bookmark-candidate
                                  (and (boundp 'bookmark-alist)
                                       bookmark-alist))))
         (selected (completing-read "bookmarks:" cands)))
    (when selected
      (bookmark-jump (cdr (assoc selected cands))))))

(with-eval-after-load 'bookmark
  (defun my-build-bookmark-candidate (bookmark)
    "Build a completion candidate from BOOKMARK."
    (let* ((name (car bookmark))
           (filename (alist-get 'filename (cdr bookmark)))
           (location (alist-get 'location (cdr bookmark)))
           (description (or filename location)))
      (cons (if description
                (format "%s (%s)" name description)
              name)
            bookmark)))

  ;; use my own bookmark if it exists
  (setq bookmark-default-file
        (expand-file-name "~/.emacs.bmk")))

(provide 'init-bookmark)
;;; init-bookmark.el ends here
