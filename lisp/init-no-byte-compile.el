;;; init-no-byte-compile.el --- code not to be byte compiled  -*- lexical-binding: t -*-

;;; Commentary:

;;; Code:

(when (boundp 'evil-mode)
  (general-imap ","
    (general-key-dispatch 'self-insert-command
      :timeout 0.5
      "/" 'my-toggle-input-method)))

(provide 'init-no-byte-compile)
;;; init-no-byte-compile.el ends here

;; Local Variables:
;; no-byte-compile: t
;; End:
