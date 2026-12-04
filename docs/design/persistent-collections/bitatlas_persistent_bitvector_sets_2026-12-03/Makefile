CXX ?= g++
CXXFLAGS ?= -std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror
CPPFLAGS += -Iinclude
PYTHON ?= python3
HEADERS := $(wildcard include/*.hpp)

.PHONY: all test collisions sanitize benchmark plots paper example archive clean
all: test example

build results:
	mkdir -p $@

build/test_set: tests/test_set.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
build/test_bitatlas: tests/test_bitatlas.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
build/test_set_collisions: tests/test_set.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -DBITATLAS_FORCE_HASH_COLLISIONS $< -o $@
build/test_bitatlas_collisions: tests/test_bitatlas.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -DBITATLAS_FORCE_HASH_COLLISIONS $< -o $@
build/test_set_sanitized: tests/test_set.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) -std=c++20 -O1 -g -Wall -Wextra -Wpedantic -Werror -fsanitize=address,undefined -fno-omit-frame-pointer $< -o $@
build/test_bitatlas_sanitized: tests/test_bitatlas.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) -std=c++20 -O1 -g -Wall -Wextra -Wpedantic -Werror -fsanitize=address,undefined -fno-omit-frame-pointer $< -o $@
build/benchmark: benchmarks/benchmark.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@
build/basic: examples/basic.cpp $(HEADERS) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< -o $@

test: build/test_set build/test_bitatlas | results
	./build/test_set > results/set_tests.json
	./build/test_bitatlas > results/bitatlas_tests.json
	$(PYTHON) scripts/check_results.py results/set_tests.json results/bitatlas_tests.json
collisions: build/test_set_collisions build/test_bitatlas_collisions | results
	./build/test_set_collisions > results/set_tests_forced_collisions.json
	./build/test_bitatlas_collisions > results/bitatlas_tests_forced_collisions.json
	$(PYTHON) scripts/check_results.py results/set_tests_forced_collisions.json results/bitatlas_tests_forced_collisions.json
sanitize: build/test_set_sanitized build/test_bitatlas_sanitized | results
	ASAN_OPTIONS=detect_leaks=0 ./build/test_set_sanitized > results/set_tests_sanitized.json
	ASAN_OPTIONS=detect_leaks=0 ./build/test_bitatlas_sanitized > results/bitatlas_tests_sanitized.json
	$(PYTHON) scripts/check_results.py results/set_tests_sanitized.json results/bitatlas_tests_sanitized.json
benchmark: build/benchmark | results
	./build/benchmark results
plots:
	$(PYTHON) benchmarks/plot_counts.py --results results --output paper/figures
paper:
	$(PYTHON) scripts/build_paper.py
example: build/basic
	./build/basic
archive:
	$(PYTHON) scripts/package.py
clean:
	rm -rf build
	rm -f paper/bitatlas.aux paper/bitatlas.log paper/bitatlas.out paper/bitatlas.fls paper/bitatlas.fdb_latexmk
