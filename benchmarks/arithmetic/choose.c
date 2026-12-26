typedef unsigned int u32;
u32 min__compare(u32 x, u32 y) { return x < y ? x : y; }
u32 min__mask(u32 x, u32 y) { u32 m = 0u - (x < y); return y ^ ((x ^ y) & m); }
u32 max__compare(u32 x, u32 y) { return x > y ? x : y; }
u32 max__mask(u32 x, u32 y) { u32 m = 0u - (x > y); return y ^ ((x ^ y) & m); }
u32 average__split(u32 x, u32 y) { return (x & y) + ((x ^ y) >> 1); }
u32 average__halves(u32 x, u32 y) { return (x >> 1) + (y >> 1) + (x & y & 1u); }
u32 parity__fold(u32 x, u32 y) { x ^= y; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return x & 1u; }
u32 parity__table(u32 x, u32 y) { x ^= y; x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; return (0x6996u >> (x & 15u)) & 1u; }
u32 ceilavg__split(u32 x, u32 y) { return (x | y) - ((x ^ y) >> 1); }
u32 ceilavg__halves(u32 x, u32 y) { return (x >> 1) + (y >> 1) + ((x | y) & 1u); }
