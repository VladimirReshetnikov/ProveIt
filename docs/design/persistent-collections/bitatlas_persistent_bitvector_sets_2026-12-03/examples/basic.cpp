#include "bitatlas.hpp"

#include <array>
#include <cstdint>
#include <iostream>

int main() {
    bitatlas::BitAtlas atlas;
    const auto epsilon = atlas.intern_bits("");
    const auto x = atlas.intern_bits("010");
    const auto y = atlas.intern_bits("110");

    auto original = atlas.insert(atlas.empty_set(), epsilon);
    original = atlas.insert(original, x);
    const auto branch = atlas.insert(original, y);

    // A persistent edit changes one bit of x and one member of the set.
    const std::array<bitatlas::BitChange, 1> edits{{{0, true}}};
    const auto edited = atlas.edit_member(original, x, edits);
    const auto joined = atlas.unite(original, edited);
    std::cout << "Original has " << atlas.size(original) << " members.\n";
    std::cout << "Union has " << atlas.size(joined) << " members.\n";
    std::cout << "Same set as independently built branch: "
              << std::boolalpha << atlas.equal(joined, branch) << '\n';

    // Bit j is stored in word[j/64] at bit position j%64 (LSB first).
    // Unused high bits in the last input word are ignored.
    const auto packed_y = atlas.intern_words(3, std::array<std::uint64_t, 1>{3});
    std::cout << "Packed import equals y: " << atlas.equal(packed_y, y) << '\n';

    // Algebra reuses registered key handles; it does not scan bitvector words.
    atlas.reset_stats();
    (void)atlas.symmetric_difference(original, edited);
    std::cout << "Payload words read by symmetric difference: "
              << atlas.stats().words.raw_words + atlas.stats().words.word_reads << '\n';
}
