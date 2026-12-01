.PHONY: paper verify

paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

verify:
	python3 code/verify_common_noise.py
	python3 code/verify_radial_stability.py
	python3 formalization/audit_certificates.py
