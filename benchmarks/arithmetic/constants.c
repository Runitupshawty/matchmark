typedef unsigned int u32;
typedef int i32;

/* All arithmetic on unsigned inputs wraps modulo 2^32. */
u32 round_up__add(u32 x) { return (x + 15u) & ~15u; }
u32 round_up__delta(u32 x) { return x + ((0u - x) & 15u); }
u32 mul15__subtract(u32 x) { return (x << 4) - x; }
u32 mul15__factor(u32 x) { u32 a = (x << 2) + x; return (a << 2) - a; }
u32 hash33__direct(u32 h, u32 c) { return ((h << 5) + h) ^ c; }
u32 hash33__split(u32 h, u32 c) { return ((h << 6) - ((h << 5) - h)) ^ c; }
