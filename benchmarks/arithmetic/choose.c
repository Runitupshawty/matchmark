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
u32 iszero__compare(u32 x) { return x == 0; }
u32 iszero__bits(u32 x) { return 1u ^ ((x | (0u - x)) >> 31); }
u32 equal__compare(u32 x, u32 y) { return x == y; }
u32 equal__bits(u32 x, u32 y) { u32 z = x ^ y; return 1u ^ ((z | (0u - z)) >> 31); }
u32 unequal__compare(u32 x, u32 y) { return x != y; }
u32 unequal__bits(u32 x, u32 y) { u32 z = x ^ y; return (z | (0u - z)) >> 31; }
u32 positive__compare(i32 x) { return x > 0; }
u32 positive__bits(i32 x) { u32 n = (u32)x; return ((n | (0u - n)) >> 31) & ~(n >> 31); }
u32 nonpositive__compare(i32 x) { return x <= 0; }
u32 nonpositive__bits(i32 x) { u32 n = (u32)x; return 1u ^ (((n | (0u - n)) >> 31) & ~(n >> 31)); }
u32 satadd__branch(u32 x, u32 y) { u32 s = x + y; return s < x ? ~0u : s; }
u32 satadd__mask(u32 x, u32 y) { u32 s = x + y; return s | (0u - (s < x)); }
u32 satsub__branch(u32 x, u32 y) { return x < y ? 0u : x - y; }
u32 satsub__mask(u32 x, u32 y) { return (x - y) & (0u - (x >= y)); }
u32 absdiff__branch(u32 x, u32 y) { return x < y ? y - x : x - y; }
u32 absdiff__mask(u32 x, u32 y) { u32 m = 0u - (x < y); return ((x - y) ^ m) - m; }
