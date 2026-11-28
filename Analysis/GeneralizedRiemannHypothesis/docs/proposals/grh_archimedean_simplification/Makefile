.PHONY: pdf checks lean audit

pdf:
	cd report && latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

checks:
	python3 checks/projection_gaussian_checks.py checks/projection_gaussian_checks.json

lean:
	cd formal && lake build
	python3 formal/check_components.py

audit:
	@test -n "$(REPO)" || (echo 'Set REPO=/path/to/pinned/ProveIt'; exit 1)
	python3 audit/source_audit.py "$(REPO)" audit/source_audit.json
