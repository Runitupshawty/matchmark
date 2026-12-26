typedef unsigned int u32;
typedef int i32;

/* All arithmetic on unsigned inputs wraps modulo 2^32. */
u32 round_up__add(u32 x) { return (x + 15u) & ~15u; }
u32 round_up__delta(u32 x) { return x + ((0u - x) & 15u); }
u32 mul15__subtract(u32 x) { return (x << 4) - x; }
u32 mul15__factor(u32 x) { u32 a = (x << 2) + x; return (a << 2) - a; }
u32 hash33__direct(u32 h, u32 c) { return ((h << 5) + h) ^ c; }
u32 hash33__split(u32 h, u32 c) { return ((h << 6) - ((h << 5) - h)) ^ c; }

/* Approximate one third with shifts, then correct the small remainder. */
u32 div3__compare(u32 x) { u32 q = (x >> 2) + (x >> 4); q += q >> 4; q += q >> 8; q += q >> 16; u32 r = x - ((q << 1) + q); return q + ((r >= 3u) + (r >= 6u) + (r >= 9u) + (r >= 12u) + (r >= 15u)); }
u32 div3__multiply(u32 x) { u32 q = (x >> 2) + (x >> 4); q += q >> 4; q += q >> 8; q += q >> 16; u32 r = x - ((q << 1) + q); return q + ((r * 11u) >> 5); }
u32 rem3__compare(u32 x) { u32 q = (x >> 2) + (x >> 4); q += q >> 4; q += q >> 8; q += q >> 16; u32 r = x - ((q << 1) + q); return r - 3u * ((r >= 3u) + (r >= 6u) + (r >= 9u) + (r >= 12u) + (r >= 15u)); }
u32 mean_fixed__split(u32 x) { return (x >> 1) + (0x12345678u >> 1) + (x & 0x12345678u & 1u); }
u32 mean_fixed__bits(u32 x) { return (x & 0x12345678u) + ((x ^ 0x12345678u) >> 1); }
u32 carry_sum__compare(u32 x, u32 y) { u32 s = x + y; return s + (s < x); }
u32 carry_sum__bits(u32 x, u32 y) { u32 s = x + y; return s + (((x & y) | ((x | y) & ~s)) >> 31); }


u32 rem3__multiply(u32 x) { u32 q = (x >> 2) + (x >> 4); q += q >> 4; q += q >> 8; q += q >> 16; u32 r = x - ((q << 1) + q); return r - 3u * ((r * 11u) >> 5); }

u32 round_nearest__add(u32 x) { return (x + 8u) & ~15u; }
u32 round_nearest__delta(u32 x) { return (x & ~15u) + ((u32)((x & 15u) >= 8u) << 4); }
u32 checksum16__fold(u32 x, u32 y) { u32 s = (x & 65535u) + (y & 65535u); return (s & 65535u) + (s >> 16); }
u32 checksum16__subtract(u32 x, u32 y) { u32 a = x & 65535u, b = y & 65535u; u32 s = (a + b) & 65535u; return s + (s < a); }
u32 scale_three_quarters__subtract(u32 x) { return x - ((x >> 2) + ((x & 3u) != 0u)); }
u32 scale_three_quarters__split(u32 x) { return (x >> 2) * 3u + (((x & 3u) * 3u) >> 2); }

/* Signed division rounds toward zero; use unsigned arithmetic for the bias. */
u32 signed_div8__bias(i32 x) { u32 n = (u32)x; return (u32)((i32)(n + ((u32)(x >> 31) & 7u)) >> 3); }
u32 signed_div8__magnitude(i32 x) { u32 m = (u32)(x >> 31); u32 a = ((u32)x ^ m) - m; return ((a >> 3) ^ m) - m; }
u32 signed_div8__remainder(i32 x) { u32 n = (u32)x, m = (u32)(x >> 31); return (u32)((i32)(n + ((m & n) ? (8u - (n & 7u)) & 7u : 0u)) >> 3); }
u32 saturate_byte__compare(u32 x) { return x > 255u ? 255u : x; }
u32 saturate_byte__mask(u32 x) { u32 m = 0u - (u32)((x >> 8) != 0u); return (x | m) & 255u; }
u32 scale_half_up__split(u32 x) { return (x >> 1) + (x & 1u); }
u32 scale_half_up__negate(u32 x) { return x - (x >> 1); }
u32 fold_byte__sum(u32 x) { return (x & 255u) + ((x >> 8) & 255u) + ((x >> 16) & 255u) + (x >> 24); }
u32 fold_byte__halves(u32 x) { u32 a = (x & 0x00ff00ffu) + ((x >> 8) & 0x00ff00ffu); return (a & 65535u) + (a >> 16); }

u32 signed_rem8__divide(i32 x) { return (u32)(x % 8); }
u32 signed_rem8__magnitude(i32 x) { u32 m = (u32)(x >> 31), a = ((u32)x ^ m) - m; return ((a & 7u) ^ m) - m; }
u32 abs_distance_fixed__compare(u32 x) { return x < 1000u ? 1000u - x : x - 1000u; }
u32 abs_distance_fixed__mask(u32 x) { u32 m = 0u - (x < 1000u); return ((x - 1000u) ^ m) - m; }
u32 abs_distance_fixed__borrow(u32 x) { u32 y = 1000u, d = x - y; u32 m = 0u - (((~x & y) | ((~x | y) & d)) >> 31); return (d ^ m) - m; }
u32 round_away_zero__bias(i32 x) { u32 n = (u32)x; return (u32)(x >> 3) + ((n >> 31 ^ 1u) & ((n & 7u) != 0u)); }
u32 round_away_zero__magnitude(i32 x) { u32 m = (u32)(x >> 31); u32 a = ((u32)x ^ m) - m; u32 q = (a >> 3) + ((a & 7u) != 0u); return (q ^ m) - m; }

/* A weighted mean, evaluated without overflowing a 32-bit intermediate. */
u32 weighted_mean__split(u32 x, u32 y) { return (x >> 2) * 3u + (y >> 2) + (((x & 3u) * 3u + (y & 3u)) >> 2); }
u32 weighted_mean__difference(u32 x, u32 y) { u32 a = x >> 2, b = x & 3u; return ((a << 2) - a) + (y >> 2) + (((b << 2) - b + (y & 3u)) >> 2); }
u32 weighted_mean__halves(u32 x, u32 y) { u32 lo = ((x & 3u) << 1) + (x & 3u) + (y & 3u); return (x >> 2) + (x >> 1 & ~1u) + (y >> 2) + (lo >> 2); }
u32 checksum32__compare(u32 x, u32 y) { u32 s = x + y; return ~(s + (s < x)); }
u32 checksum32__bits(u32 x, u32 y) { u32 s = x + y; return ~(s + (((x & y) | ((x | y) & ~s)) >> 31)); }
u32 checksum32__alternate(u32 x, u32 y) { u32 s = x + y; return ~(s + (((x & y) | ((x ^ y) & ~s)) >> 31)); }
u32 fixed_lerp__halves(u32 x, u32 y) { return (x & y) + ((x ^ y) >> 1); }
u32 fixed_lerp__parts(u32 x, u32 y) { return (x >> 1) + (y >> 1) + (x & y & 1u); }
u32 fixed_lerp__subtract(u32 x, u32 y) { return (x | y) - ((x ^ y) >> 1) - ((x ^ y) & 1u); }
u32 mean_fixed__subtract(u32 x) { return (x | 0x12345678u) - ((x ^ 0x12345678u) >> 1) - ((x ^ 0x12345678u) & 1u); }
u32 carry_sum__alternate(u32 x, u32 y) { u32 s = x + y; return s + (((x & y) | ((x ^ y) & ~s)) >> 31); }
u32 div3__other_scale(u32 x) { u32 q = (x >> 2) + (x >> 4); q += q >> 4; q += q >> 8; q += q >> 16; u32 r = x - ((q << 1) + q); return q + ((r * 43u) >> 7); }

/* Two low-bit-first checksum steps with an even feedback constant. */
u32 crc_two__steps(u32 x) { u32 p = 0x82f63b78u; x = (x >> 1) ^ (p & (0u - (x & 1u))); return (x >> 1) ^ (p & (0u - (x & 1u))); }
u32 crc_two__combined(u32 x) { u32 p = 0x82f63b78u; return (x >> 2) ^ ((p >> 1) & (0u - (x & 1u))) ^ (p & (0u - ((x >> 1) & 1u))); }
