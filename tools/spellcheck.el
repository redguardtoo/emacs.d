;;; spellcheck.el --- spell check my emacs setup in CI  -*- lexical-binding: t -*-

;; Copyright (C) 2026 Chen Bin
;;

;; This file is NOT part of GNU Emacs.

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation; either version 3, or (at your option)
;; any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program; if not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;;

;;; Code:

(defun my-aspell-args ()
  "Customize aspell args."
  (let* ((args (wucuo-aspell-cli-args t)))
    (push (format "--personal=%s" (file-truename "tools/.aspell.en.pws")) args)
    args))

(let* ((ispell-program-name "aspell")
       (ispell-extra-args (my-aspell-args)))
  ;; (wucuo-spell-check-directory "lisp" t)
  (wucuo-spell-check-file "init.el" t)
  (wucuo-spell-check-file "README.org" t))

(provide 'spellcheck)
;;; spellcheck.el ends here
