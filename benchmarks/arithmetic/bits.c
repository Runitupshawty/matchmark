typedef unsigned int u32;
typedef int i32;

/* Count adjacent groups, then combine the group counts. */
u32 popcount__sums(u32 x) { x = (x & 0x55555555u) + ((x >> 1) & 0x55555555u); x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u); x = (x + (x >> 4)) & 0x0f0f0f0fu; x += x >> 8; x += x >> 16; return x & 63u; }
u32 popcount__subtract(u32 x) { x -= (x >> 1) & 0x55555555u; x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u); x = (x + (x >> 4)) & 0x0f0f0f0fu; x += x >> 8; x += x >> 16; return x & 63u; }
u32 popcount__bytes(u32 x) { x -= (x >> 1) & 0x55555555u; x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u); x = (x + (x >> 4)) & 0x0f0f0f0fu; x = x + (x << 8); x = x + (x << 16); return x >> 24; }
u32 parity__fold(u32 x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return x & 1u; }
u32 parity__count(u32 x) { x -= (x >> 1) & 0x55555555u; x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u); x = (x + (x >> 4)) & 0x0f0f0f0fu; x += x >> 8; x += x >> 16; return x & 1u; }
u32 parity__nibble(u32 x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; return (0x6996u >> (x & 15u)) & 1u; }
u32 through_lowest__xor(u32 x) { return x ^ (x - 1u); }
u32 through_lowest__or(u32 x) { return (x & (0u - x)) | ((x & (0u - x)) - 1u); }
