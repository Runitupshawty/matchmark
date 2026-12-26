typedef unsigned int u32;
u32 bittrick_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y & (y - 1u)); }
u32 byteorder_1(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 1); }
u32 checksums_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y ^ (y >> 8)); }
u32 compare_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y < 100u); }
u32 fixed_1(u32 x, u32 y) { return ((x ^ (x >> 1)) + (y >> 8)) << 2; }
u32 hash_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y << 1); }
u32 pack_1(u32 x, u32 y) { return (x & 3u) | (y << 1); }
u32 unpack_1(u32 x, u32 y) { return (x ^ (x >> 1)) + ((y >> 8) & 255u); }
u32 bittrick_2(u32 x, u32 y) { return (x ^ (x >> 2)) + (y & (y - 1u)); }
u32 byteorder_2(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 2); }
u32 checksums_2(u32 x, u32 y) { return (x ^ (x >> 2)) + (y ^ (y >> 8)); }
u32 compare_2(u32 x, u32 y) { return (x ^ (x >> 2)) + (y < 100u); }
u32 fixed_2(u32 x, u32 y) { return ((x ^ (x >> 2)) + (y >> 8)) << 2; }
u32 hash_2(u32 x, u32 y) { return (x ^ (x >> 2)) + (y << 2); }
u32 pack_2(u32 x, u32 y) { return (x & 7u) | (y << 2); }
u32 unpack_2(u32 x, u32 y) { return (x ^ (x >> 2)) + ((y >> 8) & 255u); }
u32 bittrick_3(u32 x, u32 y) { return (x ^ (x >> 3)) + (y & (y - 1u)); }
u32 byteorder_3(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 3); }
u32 checksums_3(u32 x, u32 y) { return (x ^ (x >> 3)) + (y ^ (y >> 8)); }
u32 compare_3(u32 x, u32 y) { return (x ^ (x >> 3)) + (y < 100u); }
u32 fixed_3(u32 x, u32 y) { return ((x ^ (x >> 3)) + (y >> 8)) << 2; }
u32 hash_3(u32 x, u32 y) { return (x ^ (x >> 3)) + (y << 3); }
u32 pack_3(u32 x, u32 y) { return (x & 15u) | (y << 3); }
u32 unpack_3(u32 x, u32 y) { return (x ^ (x >> 3)) + ((y >> 8) & 255u); }
u32 bittrick_4(u32 x, u32 y) { return (x ^ (x >> 4)) + (y & (y - 1u)); }
u32 byteorder_4(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 4); }
u32 checksums_4(u32 x, u32 y) { return (x ^ (x >> 4)) + (y ^ (y >> 8)); }
u32 compare_4(u32 x, u32 y) { return (x ^ (x >> 4)) + (y < 100u); }
u32 fixed_4(u32 x, u32 y) { return ((x ^ (x >> 4)) + (y >> 8)) << 2; }
u32 hash_4(u32 x, u32 y) { return (x ^ (x >> 4)) + (y << 4); }
u32 pack_4(u32 x, u32 y) { return (x & 31u) | (y << 4); }
u32 unpack_4(u32 x, u32 y) { return (x ^ (x >> 4)) + ((y >> 8) & 255u); }
u32 bittrick_5(u32 x, u32 y) { return (x ^ (x >> 5)) + (y & (y - 1u)); }
u32 byteorder_5(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 5); }
u32 checksums_5(u32 x, u32 y) { return (x ^ (x >> 5)) + (y ^ (y >> 8)); }
u32 compare_5(u32 x, u32 y) { return (x ^ (x >> 5)) + (y < 100u); }
u32 fixed_5(u32 x, u32 y) { return ((x ^ (x >> 5)) + (y >> 8)) << 2; }
u32 hash_5(u32 x, u32 y) { return (x ^ (x >> 5)) + (y << 5); }
u32 pack_5(u32 x, u32 y) { return (x & 63u) | (y << 5); }
u32 unpack_5(u32 x, u32 y) { return (x ^ (x >> 5)) + ((y >> 8) & 255u); }
u32 bittrick_6(u32 x, u32 y) { return (x ^ (x >> 6)) + (y & (y - 1u)); }
u32 byteorder_6(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 6); }
u32 checksums_6(u32 x, u32 y) { return (x ^ (x >> 6)) + (y ^ (y >> 8)); }
u32 compare_6(u32 x, u32 y) { return (x ^ (x >> 6)) + (y < 100u); }
u32 fixed_6(u32 x, u32 y) { return ((x ^ (x >> 6)) + (y >> 8)) << 2; }
u32 hash_6(u32 x, u32 y) { return (x ^ (x >> 6)) + (y << 6); }
u32 pack_6(u32 x, u32 y) { return (x & 127u) | (y << 6); }
u32 unpack_6(u32 x, u32 y) { return (x ^ (x >> 6)) + ((y >> 8) & 255u); }
u32 bittrick_7(u32 x, u32 y) { return (x ^ (x >> 7)) + (y & (y - 1u)); }
u32 byteorder_7(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 7); }
u32 checksums_7(u32 x, u32 y) { return (x ^ (x >> 7)) + (y ^ (y >> 8)); }
u32 compare_7(u32 x, u32 y) { return (x ^ (x >> 7)) + (y < 100u); }
u32 fixed_7(u32 x, u32 y) { return ((x ^ (x >> 7)) + (y >> 8)) << 2; }
u32 hash_7(u32 x, u32 y) { return (x ^ (x >> 7)) + (y << 7); }
u32 pack_7(u32 x, u32 y) { return (x & 255u) | (y << 7); }
u32 unpack_7(u32 x, u32 y) { return (x ^ (x >> 7)) + ((y >> 8) & 255u); }
u32 bittrick_8(u32 x, u32 y) { return (x ^ (x >> 8)) + (y & (y - 1u)); }
u32 byteorder_8(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 8); }
u32 checksums_8(u32 x, u32 y) { return (x ^ (x >> 8)) + (y ^ (y >> 8)); }
u32 compare_8(u32 x, u32 y) { return (x ^ (x >> 8)) + (y < 100u); }
u32 fixed_8(u32 x, u32 y) { return ((x ^ (x >> 8)) + (y >> 8)) << 2; }
u32 hash_8(u32 x, u32 y) { return (x ^ (x >> 8)) + (y << 8); }
u32 pack_8(u32 x, u32 y) { return (x & 1u) | (y << 8); }
u32 unpack_8(u32 x, u32 y) { return (x ^ (x >> 8)) + ((y >> 8) & 255u); }
u32 bittrick_9(u32 x, u32 y) { return (x ^ (x >> 9)) + (y & (y - 1u)); }
u32 byteorder_9(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 9); }
u32 checksums_9(u32 x, u32 y) { return (x ^ (x >> 9)) + (y ^ (y >> 8)); }
u32 compare_9(u32 x, u32 y) { return (x ^ (x >> 9)) + (y < 100u); }
u32 fixed_9(u32 x, u32 y) { return ((x ^ (x >> 9)) + (y >> 8)) << 2; }
u32 hash_9(u32 x, u32 y) { return (x ^ (x >> 9)) + (y << 9); }
u32 pack_9(u32 x, u32 y) { return (x & 3u) | (y << 9); }
u32 unpack_9(u32 x, u32 y) { return (x ^ (x >> 9)) + ((y >> 8) & 255u); }
u32 bittrick_10(u32 x, u32 y) { return (x ^ (x >> 10)) + (y & (y - 1u)); }
u32 byteorder_10(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 10); }
u32 checksums_10(u32 x, u32 y) { return (x ^ (x >> 10)) + (y ^ (y >> 8)); }
u32 compare_10(u32 x, u32 y) { return (x ^ (x >> 10)) + (y < 100u); }
u32 fixed_10(u32 x, u32 y) { return ((x ^ (x >> 10)) + (y >> 8)) << 2; }
u32 hash_10(u32 x, u32 y) { return (x ^ (x >> 10)) + (y << 10); }
u32 pack_10(u32 x, u32 y) { return (x & 7u) | (y << 10); }
u32 unpack_10(u32 x, u32 y) { return (x ^ (x >> 10)) + ((y >> 8) & 255u); }
u32 bittrick_11(u32 x, u32 y) { return (x ^ (x >> 11)) + (y & (y - 1u)); }
u32 byteorder_11(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 11); }
u32 checksums_11(u32 x, u32 y) { return (x ^ (x >> 11)) + (y ^ (y >> 8)); }
u32 compare_11(u32 x, u32 y) { return (x ^ (x >> 11)) + (y < 100u); }
u32 fixed_11(u32 x, u32 y) { return ((x ^ (x >> 11)) + (y >> 8)) << 2; }
u32 hash_11(u32 x, u32 y) { return (x ^ (x >> 11)) + (y << 11); }
u32 pack_11(u32 x, u32 y) { return (x & 15u) | (y << 11); }
u32 unpack_11(u32 x, u32 y) { return (x ^ (x >> 11)) + ((y >> 8) & 255u); }
u32 bittrick_12(u32 x, u32 y) { return (x ^ (x >> 12)) + (y & (y - 1u)); }
u32 byteorder_12(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 12); }
u32 checksums_12(u32 x, u32 y) { return (x ^ (x >> 12)) + (y ^ (y >> 8)); }
u32 compare_12(u32 x, u32 y) { return (x ^ (x >> 12)) + (y < 100u); }
u32 fixed_12(u32 x, u32 y) { return ((x ^ (x >> 12)) + (y >> 8)) << 2; }
u32 hash_12(u32 x, u32 y) { return (x ^ (x >> 12)) + (y << 12); }
u32 pack_12(u32 x, u32 y) { return (x & 31u) | (y << 12); }
u32 unpack_12(u32 x, u32 y) { return (x ^ (x >> 12)) + ((y >> 8) & 255u); }
u32 rounding_1(u32 x, u32 y) { return ((x ^ (x >> 1)) + y + 7u) & ~7u; }
u32 rounding_2(u32 x, u32 y) { return ((x ^ (x >> 2)) + y + 7u) & ~7u; }
u32 clamp_3(u32 x, u32 y) { return (x & ~(0u - (x >> 31))) + (y ^ (y >> 3)); }
u32 clamp_4(u32 x, u32 y) { return (x & ~(0u - (x >> 31))) + (y ^ (y >> 4)); }
