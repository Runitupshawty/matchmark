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
