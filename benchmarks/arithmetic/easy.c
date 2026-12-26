typedef unsigned int u32;
u32 bittrick_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y & (y - 1u)); }
u32 byteorder_1(u32 x, u32 y) { return ((x & 255u) << 24) | ((x >> 8) & 255u) | (y << 1); }
u32 checksums_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y ^ (y >> 8)); }
u32 compare_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y < 100u); }
u32 fixed_1(u32 x, u32 y) { return ((x ^ (x >> 1)) + (y >> 8)) << 2; }
u32 hash_1(u32 x, u32 y) { return (x ^ (x >> 1)) + (y << 1); }
u32 pack_1(u32 x, u32 y) { return (x & 3u) | (y << 1); }
u32 unpack_1(u32 x, u32 y) { return (x ^ (x >> 1)) + ((y >> 8) & 255u); }
u32 rounding_1(u32 x, u32 y) { return ((x ^ (x >> 1)) + y + 7u) & ~7u; }
u32 clamp_3(u32 x, u32 y) { return (x & ~(0u - (x >> 31))) + (y ^ (y >> 3)); }
