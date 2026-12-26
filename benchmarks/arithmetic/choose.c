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
u32 signedavg__split(i32 x, i32 y) { return (u32)((x & y) + ((x ^ y) >> 1)); }
u32 signedavg__biased(i32 x, i32 y) { u32 a = (u32)x ^ 0x80000000u, b = (u32)y ^ 0x80000000u; return ((a & b) + ((a ^ b) >> 1)) ^ 0x80000000u; }
u32 signedceilavg__split(i32 x, i32 y) { return (u32)((x | y) - ((x ^ y) >> 1)); }
u32 signedceilavg__biased(i32 x, i32 y) { u32 a = (u32)x ^ 0x80000000u, b = (u32)y ^ 0x80000000u; return ((a | b) - ((a ^ b) >> 1)) ^ 0x80000000u; }
u32 lessthan__compare(u32 x, u32 y) { return x < y; }
u32 lessthan__carry(u32 x, u32 y) { u32 d = x - y; return ((~x & y) | (~(x ^ y) & d)) >> 31; }
u32 atmost__compare(u32 x, u32 y) { return x <= y; }
u32 atmost__carry(u32 x, u32 y) { u32 d = y - x; return 1u ^ (((~y & x) | (~(y ^ x) & d)) >> 31); }
u32 signedless__compare(i32 x, i32 y) { return x < y; }
u32 signedless__bits(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, d = a - b; return ((a ^ b) & (a ^ d) ^ d) >> 31; }
u32 at_least__compare(u32 x, u32 y) { return x >= y; }
u32 at_least__carry(u32 x, u32 y) { u32 d = x - y; return 1u ^ (((~x & y) | (~(x ^ y) & d)) >> 31); }
u32 greater__compare(u32 x, u32 y) { return x > y; }
u32 greater__carry(u32 x, u32 y) { u32 d = y - x; return ((~y & x) | (~(y ^ x) & d)) >> 31; }
u32 signedatmost__compare(i32 x, i32 y) { return x <= y; }
u32 signedatmost__bits(i32 x, i32 y) { u32 a = (u32)y, b = (u32)x, d = a - b; return 1u ^ (((a ^ b) & (a ^ d) ^ d) >> 31); }
u32 signedgreater__compare(i32 x, i32 y) { return x > y; }
u32 signedgreater__bits(i32 x, i32 y) { u32 a = (u32)y, b = (u32)x, d = a - b; return ((a ^ b) & (a ^ d) ^ d) >> 31; }
u32 signedatleast__compare(i32 x, i32 y) { return x >= y; }
u32 signedatleast__bits(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, d = a - b; return 1u ^ (((a ^ b) & (a ^ d) ^ d) >> 31); }
u32 lessthan__borrow(u32 x, u32 y) { u32 d = x - y; return ((~x & y) | ((~x | y) & d)) >> 31; }
u32 atmost__borrow(u32 x, u32 y) { u32 d = y - x; return 1u ^ (((~y & x) | ((~y | x) & d)) >> 31); }
u32 at_least__borrow(u32 x, u32 y) { u32 d = x - y; return 1u ^ (((~x & y) | ((~x | y) & d)) >> 31); }
u32 greater__borrow(u32 x, u32 y) { u32 d = y - x; return ((~y & x) | ((~y | x) & d)) >> 31; }
u32 average__subtract(u32 x, u32 y) { return (x | y) - ((x ^ y) >> 1) - ((x ^ y) & 1u); }
u32 ceilavg__add(u32 x, u32 y) { return (x & y) + ((x ^ y) >> 1) + ((x ^ y) & 1u); }
u32 signed_satadd__branch(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, s = a + b; u32 ov = (~(a ^ b) & (a ^ s)) >> 31; return ov ? 0x7fffffffu + (a >> 31) : s; }
u32 signed_satadd__mask(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, s = a + b; u32 m = 0u - ((~(a ^ b) & (a ^ s)) >> 31); return (s & ~m) | ((0x7fffffffu + (a >> 31)) & m); }
u32 signed_satsub__branch(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, s = a - b; u32 ov = ((a ^ b) & (a ^ s)) >> 31; return ov ? 0x7fffffffu + (a >> 31) : s; }
u32 signed_satsub__mask(i32 x, i32 y) { u32 a = (u32)x, b = (u32)y, s = a - b; u32 m = 0u - (((a ^ b) & (a ^ s)) >> 31); return (s & ~m) | ((0x7fffffffu + (a >> 31)) & m); }
u32 minthree__nested(u32 x, u32 y, u32 z) { u32 m = x < y ? x : y; return m < z ? m : z; }
u32 minthree__mask(u32 x, u32 y, u32 z) { u32 m = 0u - (x < y); u32 a = y ^ ((x ^ y) & m); m = 0u - (a < z); return z ^ ((a ^ z) & m); }
u32 maxthree__nested(u32 x, u32 y, u32 z) { u32 m = x > y ? x : y; return m > z ? m : z; }
u32 maxthree__mask(u32 x, u32 y, u32 z) { u32 m = 0u - (x > y); u32 a = y ^ ((x ^ y) & m); m = 0u - (a > z); return z ^ ((a ^ z) & m); }
u32 clamp__nested(u32 x, u32 lo, u32 hi) { u32 m = x < lo ? lo : x; return m > hi ? hi : m; }
u32 clamp__mask(u32 x, u32 lo, u32 hi) { u32 d = x - lo; u32 m = 0u - (((~x & lo) | ((~x | lo) & d)) >> 31); u32 a = x ^ ((x ^ lo) & m); d = hi - a; m = 0u - (((~hi & a) | ((~hi | a) & d)) >> 31); return a ^ ((a ^ hi) & m); }
u32 sign__compare(i32 x) { return (u32)(x > 0) - (u32)(x < 0); }
u32 sign__bits(i32 x) { u32 n = (u32)x, nz = (n | (0u - n)) >> 31; return (nz & ~(n >> 31)) - (n >> 31); }
