.PHONY: all verify verify-symbolic clean

all: three_player_games.pdf

three_player_games.pdf: three_player_games.tex
	pdflatex -interaction=nonstopmode -halt-on-error three_player_games.tex
	pdflatex -interaction=nonstopmode -halt-on-error three_player_games.tex
	pdflatex -interaction=nonstopmode -halt-on-error three_player_games.tex

verify:
	python3 code/verify.py

verify-symbolic:
	python3 verification/check_gate.py

clean:
	rm -f three_player_games.aux three_player_games.log three_player_games.out three_player_games.toc
