typedef unsigned int u32;
u32 mix1(u32 x, u32 y) { return (x ^ y) + (x & y); }
u32 mix2(u32 x, u32 y) { return (x | y) - (x & y); }
u32 round1(u32 x) { return (x + 7u) & ~7u; }
u32 pack1(u32 x, u32 y) { return (x & 255u) | (y << 8); }
u32 check1(u32 x, u32 y) { return x < y; }
