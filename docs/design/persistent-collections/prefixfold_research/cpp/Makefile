CXX ?= g++
CXXFLAGS ?= -std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror

.PHONY: all test benchmark sanitize clean
all: test benchmark

tests: tests.cpp prefixfold.hpp
	$(CXX) $(CXXFLAGS) tests.cpp -o tests

test: tests
	./tests > test-results.txt
	cat test-results.txt

benchmark: benchmark.cpp prefixfold.hpp
	$(CXX) $(CXXFLAGS) benchmark.cpp -o benchmark
	./benchmark > operation-counts.csv

sanitize: tests.cpp prefixfold.hpp
	$(CXX) -std=c++20 -O1 -g -Wall -Wextra -Wpedantic -fsanitize=address,undefined -fno-omit-frame-pointer tests.cpp -o tests-sanitized
	ASAN_OPTIONS=detect_leaks=0 ./tests-sanitized > sanitizer-results.txt
	cat sanitizer-results.txt

clean:
	rm -f tests tests-sanitized benchmark
