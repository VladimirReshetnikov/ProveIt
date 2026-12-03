.PHONY: all pdf verify verify-symbolic clean

all: pdf

pdf:
	$(MAKE) -C three_player_games all
	$(MAKE) -C isotropic_normalization all

verify:
	python3 three_player_games/code/verify.py
	python3 isotropic_normalization/verification/verify_exact.py

verify-symbolic:
	python3 three_player_games/verification/check_gate.py

clean:
	$(MAKE) -C three_player_games clean
	$(MAKE) -C isotropic_normalization clean
