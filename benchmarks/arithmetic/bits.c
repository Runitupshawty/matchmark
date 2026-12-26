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

/* Reverse the order of bits by swapping successively larger or smaller groups. */
u32 reverse__small(u32 x) { x = ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u); x = ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u); x = ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu); x = ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu); return (x << 16) | (x >> 16); }
u32 reverse__large(u32 x) { x = (x << 16) | (x >> 16); u32 d = (x ^ (x >> 8)) & 0x00ff00ffu; x ^= d ^ (d << 8); d = (x ^ (x >> 4)) & 0x0f0f0f0fu; x ^= d ^ (d << 4); d = (x ^ (x >> 2)) & 0x33333333u; x ^= d ^ (d << 2); d = (x ^ (x >> 1)) & 0x55555555u; return x ^ d ^ (d << 1); }
u32 byteswap__groups(u32 x) { x = ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu); return (x << 16) | (x >> 16); }
u32 byteswap__separate(u32 x) { return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24); }
u32 nibbleswap__mask(u32 x) { return ((x & 0x0f0f0f0fu) << 4) | ((x >> 4) & 0x0f0f0f0fu); }
u32 nibbleswap__xor(u32 x) { u32 d = (x ^ (x >> 4)) & 0x0f0f0f0fu; return x ^ d ^ (d << 4); }
u32 pairswap__mask(u32 x) { return ((x & 0x33333333u) << 2) | ((x >> 2) & 0x33333333u); }
u32 pairswap__xor(u32 x) { u32 d = (x ^ (x >> 2)) & 0x33333333u; return x ^ d ^ (d << 2); }

/* Select and exchange fields using a mask supplied by the caller. */
u32 insert__or(u32 a, u32 b, u32 m) { return (a & ~m) | (b & m); }
u32 insert__sum(u32 a, u32 b, u32 m) { return (a & ~m) + (b & m); }

/* Propagate the highest set bit and derive related results. */
u32 highest__subtract(u32 x) { x |= x >> 1; x |= x >> 2; x |= x >> 4; x |= x >> 8; x |= x >> 16; return x - (x >> 1); }
u32 highest__xor(u32 x) { x |= x >> 1; x |= x >> 2; x |= x >> 4; x |= x >> 8; x |= x >> 16; return x ^ (x >> 1); }
u32 signed_byte__shift(u32 x) { return (u32)((i32)(x << 24) >> 24); }
u32 signed_byte__bias(u32 x) { return (x & 127u) - (x & 128u); }
u32 signed_half__shift(u32 x) { return (u32)((i32)(x << 16) >> 16); }
u32 signed_half__bias(u32 x) { return (x & 32767u) - (x & 32768u); }

/* Detect zero bytes and powers of two without loops. */
u32 has_zero_byte__subtract(u32 x) { return (((x - 0x01010101u) & ~x & 0x80808080u) != 0u); }
u32 has_zero_byte__add(u32 x) { u32 t = ((x & 0x7f7f7f7fu) + 0x7f7f7f7fu) | x | 0x7f7f7f7fu; return t != 0xffffffffu; }
u32 power_two__compare(u32 x) { return x != 0u && (x & (x - 1u)) == 0u; }
u32 power_two__bits(u32 x) { u32 y = x & (x - 1u); return ((x | (0u - x)) >> 31) & (1u ^ ((y | (0u - y)) >> 31)); }
u32 at_most_one__compare(u32 x) { return (x & (x - 1u)) == 0u; }
u32 at_most_one__bits(u32 x) { u32 y = x & (x - 1u); return 1u ^ ((y | (0u - y)) >> 31); }
u32 equal_bytes__subtract(u32 x, u32 y) { u32 z = x ^ y; return (((z - 0x01010101u) & ~z & 0x80808080u) != 0u); }
u32 equal_bytes__add(u32 x, u32 y) { u32 z = x ^ y; u32 t = ((z & 0x7f7f7f7fu) + 0x7f7f7f7fu) | z | 0x7f7f7f7fu; return t != 0xffffffffu; }

/* Pack bytes, extract fields, and rotate by a caller-supplied count. */
u32 pack_bytes__or(u32 a, u32 b, u32 c) { return (a & 255u) | ((b & 255u) << 8) | ((c & 255u) << 16); }
u32 pack_bytes__sum(u32 a, u32 b, u32 c) { return (a & 255u) + ((b & 255u) << 8) + ((c & 255u) << 16); }
u32 pack_bytes__xor(u32 a, u32 b, u32 c) { return (a & 255u) ^ ((b & 255u) << 8) ^ ((c & 255u) << 16); }
u32 pack_halves__or(u32 a, u32 b) { return (a & 65535u) | (b << 16); }
u32 pack_halves__sum(u32 a, u32 b) { return (a & 65535u) + (b << 16); }
u32 extract_signed__shift(u32 x, u32 n) { n &= 15u; return (u32)((i32)(x << (16u - n)) >> 24); }
u32 extract_signed__mask(u32 x, u32 n) { u32 y = (x >> ((n & 15u) + 8u)) & 255u; return (y & 127u) - (y & 128u); }
u32 rotate__shifts(u32 x, u32 n) { n &= 31u; return (x << n) | (x >> ((0u - n) & 31u)); }
u32 rotate__split(u32 x, u32 n) { n &= 31u; return (x << n) | ((x >> 1) >> ((31u - n) & 31u)); }
u32 different_bits__fold(u32 x, u32 y) { u32 z = x ^ y; return (z | (0u - z)) >> 31; }
u32 different_bits__compare(u32 x, u32 y) { return x != y; }

u32 adjacent_swap__mask(u32 x) { return ((x & 0x55555555u) << 1) | ((x >> 1) & 0x55555555u); }
u32 adjacent_swap__xor(u32 x) { u32 d = (x ^ (x >> 1)) & 0x55555555u; return x ^ d ^ (d << 1); }
u32 swap_byte_pairs__mask(u32 x) { return ((x & 0x00ff00ffu) << 8) | ((x >> 8) & 0x00ff00ffu); }
u32 swap_byte_pairs__xor(u32 x) { u32 d = (x ^ (x >> 8)) & 0x00ff00ffu; return x ^ d ^ (d << 8); }
u32 odd_parity__fold(u32 x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return (x & 1u) ^ 1u; }
u32 odd_parity__nibble(u32 x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; return (0x9669u >> (x & 15u)) & 1u; }

/* Convert between a binary value and its Gray-coded bit pattern. */
u32 ungray__cascade(u32 x) { x ^= x >> 16; x ^= x >> 8; x ^= x >> 4; x ^= x >> 2; x ^= x >> 1; return x; }
u32 ungray__sum_groups(u32 x) { u32 a = x ^ (x >> 1); u32 b = (x >> 2) ^ (x >> 3); u32 c = (x >> 4) ^ (x >> 5); u32 d = (x >> 6) ^ (x >> 7); u32 y = a ^ b ^ c ^ d; return y ^ (y >> 8) ^ (y >> 16) ^ (y >> 24); }
u32 bit_difference_count__subtract(u32 x, u32 y) { u32 z = x ^ y; z -= (z >> 1) & 0x55555555u; z = (z & 0x33333333u) + ((z >> 2) & 0x33333333u); z = (z + (z >> 4)) & 0x0f0f0f0fu; z += z >> 8; z += z >> 16; return z & 63u; }
u32 bit_difference_count__sums(u32 x, u32 y) { u32 z = x ^ y; z = (z & 0x55555555u) + ((z >> 1) & 0x55555555u); z = (z & 0x33333333u) + ((z >> 2) & 0x33333333u); z = (z + (z >> 4)) & 0x0f0f0f0fu; z += z >> 8; z += z >> 16; return z & 63u; }

u32 fill_below__or(u32 x) { x |= x >> 1; x |= x >> 2; x |= x >> 4; x |= x >> 8; x |= x >> 16; return x; }
u32 fill_below__add(u32 x) { x += (x >> 1) & ~x; x += (x >> 2) & ~x; x += (x >> 4) & ~x; x += (x >> 8) & ~x; x += (x >> 16) & ~x; return x; }
u32 clear_lowest__and(u32 x) { return x & (x - 1u); }
u32 clear_lowest__nonzero(u32 x) { return x & (x - (x != 0u)); }
u32 lowest__negative(u32 x) { return x & (0u - x); }
u32 lowest__nonzero(u32 x) { return x ^ (x & (x - (x != 0u))); }
