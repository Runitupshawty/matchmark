typedef unsigned int u32;
u32 min_compare(u32 x, u32 y) { return x < y ? x : y; }
u32 min_mask(u32 x, u32 y) { u32 m = 0u - (x < y); return y ^ ((x ^ y) & m); }
u32 max_compare(u32 x, u32 y) { return x > y ? x : y; }
u32 max_mask(u32 x, u32 y) { u32 m = 0u - (x > y); return y ^ ((x ^ y) & m); }
u32 average_split(u32 x, u32 y) { return (x & y) + ((x ^ y) >> 1); }
u32 average_halves(u32 x, u32 y) { return (x >> 1) + (y >> 1) + (x & y & 1u); }
u32 parity_fold(u32 x, u32 y) { x ^= y; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return x & 1u; }
u32 parity_table(u32 x, u32 y) { x ^= y; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; return (0x6996u >> (x & 15u)) & 1u; }
u32 clear_and(u32 x, u32 y) { return (x & (x - 1u)) ^ y; }
u32 clear_xor(u32 x, u32 y) { return (x ^ (x & (0u - x))) ^ y; }
