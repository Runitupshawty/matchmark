typedef unsigned int u32;
u32 min__compare(u32 x, u32 y) { return x < y ? x : y; }
u32 min__mask(u32 x, u32 y) { u32 m = 0u - (x < y); return y ^ ((x ^ y) & m); }
u32 max__compare(u32 x, u32 y) { return x > y ? x : y; }
u32 max__mask(u32 x, u32 y) { u32 m = 0u - (x > y); return y ^ ((x ^ y) & m); }
u32 average__split(u32 x, u32 y) { return (x & y) + ((x ^ y) >> 1); }
u32 average__halves(u32 x, u32 y) { return (x >> 1) + (y >> 1) + (x & y & 1u); }
u32 ceilavg__split(u32 x, u32 y) { return (x | y) - ((x ^ y) >> 1); }
u32 ceilavg__halves(u32 x, u32 y) { return (x >> 1) + (y >> 1) + ((x | y) & 1u); }

typedef int i32;
u32 absolute__xor(i32 x) { u32 m = (u32)(x >> 31); return ((u32)x ^ m) - m; }
u32 absolute__add(i32 x) { u32 m = (u32)(x >> 31); return ((u32)x + m) ^ m; }
u32 nonzero__compare(u32 x) { return x != 0; }
u32 nonzero__bits(u32 x) { return (x | (0u - x)) >> 31; }
