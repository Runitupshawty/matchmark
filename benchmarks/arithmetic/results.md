# Arithmetic benchmark

116 of 120 pairs settled; 116 within 120 seconds.

Without branches or jumps: 104 pairs; 100 settled, 100 within 120 seconds.

With branches or jumps: 16 pairs; 16 settled, 16 within 120 seconds.

| Pair | Verdict | Seconds | Reason |
|---|---|---:|---|
| popcount__sums-vs-popcount__subtract | equivalent | 71.24 |  |
| popcount__sums-vs-popcount__bytes | equivalent | 74.37 |  |
| popcount__subtract-vs-popcount__bytes | equivalent | 59.05 |  |
| parity__fold-vs-parity__count | equivalent | 96.76 |  |
| parity__fold-vs-parity__nibble | equivalent | 37.67 |  |
| parity__count-vs-parity__nibble | equivalent | 92.55 |  |
| through_lowest__xor-vs-through_lowest__or | equivalent | 37.09 |  |
| reverse__small-vs-reverse__large | equivalent | 59.71 |  |
| byteswap__groups-vs-byteswap__separate | equivalent | 38.64 |  |
| nibbleswap__mask-vs-nibbleswap__xor | equivalent | 39.73 |  |
| pairswap__mask-vs-pairswap__xor | equivalent | 39.36 |  |
| insert__or-vs-insert__sum | equivalent | 34.96 |  |
| highest__subtract-vs-highest__xor | equivalent | 44.58 |  |
| signed_byte__shift-vs-signed_byte__bias | equivalent | 37.00 |  |
| signed_half__shift-vs-signed_half__bias | equivalent | 38.59 |  |
| has_zero_byte__subtract-vs-has_zero_byte__add | equivalent | 38.16 |  |
| power_two__compare-vs-power_two__bits | equivalent | 39.73 |  |
| at_most_one__compare-vs-at_most_one__bits | equivalent | 38.57 |  |
| equal_bytes__subtract-vs-equal_bytes__add | equivalent | 39.51 |  |
| pack_bytes__or-vs-pack_bytes__sum | equivalent | 38.15 |  |
| pack_bytes__or-vs-pack_bytes__xor | equivalent | 38.02 |  |
| pack_bytes__sum-vs-pack_bytes__xor | equivalent | 37.47 |  |
| pack_halves__or-vs-pack_halves__sum | equivalent | 36.99 |  |
| extract_signed__shift-vs-extract_signed__mask | equivalent | 40.42 |  |
| rotate__shifts-vs-rotate__split | equivalent | 45.81 |  |
| different_bits__fold-vs-different_bits__compare | equivalent | 38.95 |  |
| adjacent_swap__mask-vs-adjacent_swap__xor | equivalent | 38.52 |  |
| swap_byte_pairs__mask-vs-swap_byte_pairs__xor | equivalent | 38.76 |  |
| odd_parity__fold-vs-odd_parity__nibble | equivalent | 37.14 |  |
| ungray__cascade-vs-ungray__sum_groups | equivalent | 101.67 |  |
| bit_difference_count__subtract-vs-bit_difference_count__sums | equivalent | 55.99 |  |
| fill_below__or-vs-fill_below__add | equivalent | 54.82 |  |
| clear_lowest__and-vs-clear_lowest__nonzero | equivalent | 37.07 |  |
| lowest__negative-vs-lowest__nonzero | equivalent | 40.02 |  |
| min__compare-vs-min__mask | equivalent | 40.16 |  |
| max__compare-vs-max__mask | equivalent | 39.20 |  |
| average__split-vs-average__halves | equivalent | 43.93 |  |
| average__split-vs-average__subtract | equivalent | 40.54 |  |
| average__halves-vs-average__subtract | equivalent | 44.60 |  |
| ceilavg__split-vs-ceilavg__halves | equivalent | 45.88 |  |
| ceilavg__split-vs-ceilavg__add | equivalent | 40.63 |  |
| ceilavg__halves-vs-ceilavg__add | equivalent | 45.88 |  |
| absolute__xor-vs-absolute__add | equivalent | 38.93 |  |
| nonzero__compare-vs-nonzero__bits | equivalent | 37.59 |  |
| iszero__compare-vs-iszero__bits | equivalent | 37.27 |  |
| equal__compare-vs-equal__bits | equivalent | 38.04 |  |
| unequal__compare-vs-unequal__bits | equivalent | 38.34 |  |
| positive__compare-vs-positive__bits | equivalent | 37.55 |  |
| nonpositive__compare-vs-nonpositive__bits | equivalent | 35.53 |  |
| satadd__branch-vs-satadd__mask | equivalent | 35.94 |  |
| satsub__branch-vs-satsub__mask | equivalent | 36.29 |  |
| absdiff__branch-vs-absdiff__mask | equivalent | 43.94 |  |
| signedavg__split-vs-signedavg__biased | equivalent | 41.79 |  |
| signedceilavg__split-vs-signedceilavg__biased | equivalent | 39.65 |  |
| lessthan__compare-vs-lessthan__carry | equivalent | 37.82 |  |
| lessthan__compare-vs-lessthan__borrow | equivalent | 38.89 |  |
| lessthan__carry-vs-lessthan__borrow | equivalent | 36.73 |  |
| atmost__compare-vs-atmost__carry | equivalent | 37.43 |  |
| atmost__compare-vs-atmost__borrow | equivalent | 39.15 |  |
| atmost__carry-vs-atmost__borrow | equivalent | 39.10 |  |
| signedless__compare-vs-signedless__bits | equivalent | 35.70 |  |
| at_least__compare-vs-at_least__carry | equivalent | 38.29 |  |
| at_least__compare-vs-at_least__borrow | equivalent | 38.82 |  |
| at_least__carry-vs-at_least__borrow | equivalent | 38.41 |  |
| greater__compare-vs-greater__carry | equivalent | 37.77 |  |
| greater__compare-vs-greater__borrow | equivalent | 38.11 |  |
| greater__carry-vs-greater__borrow | equivalent | 38.03 |  |
| signedatmost__compare-vs-signedatmost__bits | equivalent | 38.14 |  |
| signedgreater__compare-vs-signedgreater__bits | equivalent | 38.44 |  |
| signedatleast__compare-vs-signedatleast__bits | equivalent | 38.37 |  |
| signed_satadd__branch-vs-signed_satadd__mask | equivalent | 40.18 |  |
| signed_satsub__branch-vs-signed_satsub__mask | equivalent | 40.88 |  |
| minthree__nested-vs-minthree__mask | equivalent | 44.45 |  |
| maxthree__nested-vs-maxthree__mask | equivalent | 42.30 |  |
| clamp__nested-vs-clamp__mask | equivalent | 46.77 |  |
| sign__compare-vs-sign__bits | equivalent | 40.66 |  |
| round_up__add-vs-round_up__delta | equivalent | 37.53 |  |
| mul15__subtract-vs-mul15__factor | equivalent | 52.77 |  |
| hash33__direct-vs-hash33__split | equivalent | 48.36 |  |
| div3__compare-vs-div3__multiply | unknown | 120.21 | In 155829 trial runs both sides gave the same results. There is no proof that the results are always the same. The SAT solver found no answer in 78 seconds. Left to prove: (((((if BitVec.ult (if BitV… |
| div3__compare-vs-div3__other_scale | unknown | 120.21 | In 140583 trial runs both sides gave the same results. There is no proof that the results are always the same. The SAT solver found no answer in 78 seconds. Left to prove: (((((if BitVec.ult (if BitV… |
| div3__multiply-vs-div3__other_scale | unknown | 110.00 | In 1259184 trial runs both sides gave the same results. There is no proof that the results are always the same. The SAT solver found no answer in 78 seconds. Left to prove: ((a0 - ((((a0 >>> 2 + a0 >… |
| rem3__compare-vs-rem3__multiply | unknown | 120.25 | In 139999 trial runs both sides gave the same results. There is no proof that the results are always the same. The SAT solver found no answer in 78 seconds. The search stopped: the proof was not fini… |
| mean_fixed__split-vs-mean_fixed__bits | equivalent | 33.65 |  |
| mean_fixed__split-vs-mean_fixed__subtract | equivalent | 37.16 |  |
| mean_fixed__bits-vs-mean_fixed__subtract | equivalent | 39.64 |  |
| carry_sum__compare-vs-carry_sum__bits | equivalent | 37.85 |  |
| carry_sum__compare-vs-carry_sum__alternate | equivalent | 39.74 |  |
| carry_sum__bits-vs-carry_sum__alternate | equivalent | 39.44 |  |
| round_nearest__add-vs-round_nearest__delta | equivalent | 36.48 |  |
| checksum16__fold-vs-checksum16__subtract | equivalent | 45.76 |  |
| scale_three_quarters__subtract-vs-scale_three_quarters__split | equivalent | 51.28 |  |
| signed_div8__bias-vs-signed_div8__magnitude | equivalent | 41.37 |  |
| signed_div8__bias-vs-signed_div8__remainder | equivalent | 42.03 |  |
| signed_div8__magnitude-vs-signed_div8__remainder | equivalent | 46.32 |  |
| saturate_byte__compare-vs-saturate_byte__mask | equivalent | 38.41 |  |
| scale_half_up__split-vs-scale_half_up__negate | equivalent | 39.15 |  |
| fold_byte__sum-vs-fold_byte__halves | equivalent | 52.32 |  |
| signed_rem8__divide-vs-signed_rem8__magnitude | equivalent | 39.51 |  |
| abs_distance_fixed__compare-vs-abs_distance_fixed__mask | equivalent | 39.62 |  |
| abs_distance_fixed__compare-vs-abs_distance_fixed__borrow | equivalent | 39.84 |  |
| abs_distance_fixed__mask-vs-abs_distance_fixed__borrow | equivalent | 39.55 |  |
| round_away_zero__bias-vs-round_away_zero__magnitude | equivalent | 43.65 |  |
| weighted_mean__split-vs-weighted_mean__difference | equivalent | 96.45 |  |
| weighted_mean__split-vs-weighted_mean__halves | equivalent | 77.45 |  |
| weighted_mean__difference-vs-weighted_mean__halves | equivalent | 90.57 |  |
| checksum32__compare-vs-checksum32__bits | equivalent | 38.65 |  |
| checksum32__compare-vs-checksum32__alternate | equivalent | 39.60 |  |
| checksum32__bits-vs-checksum32__alternate | equivalent | 38.63 |  |
| crc_two__steps-vs-crc_two__combined | equivalent | 42.56 |  |
| bittrick_1-O1-O2 | equivalent | 38.42 |  |
| byteorder_1-O1-O2 | equivalent | 38.17 |  |
| checksums_1-O1-O2 | equivalent | 37.73 |  |
| compare_1-O1-O2 | equivalent | 38.31 |  |
| fixed_1-O1-O2 | equivalent | 38.22 |  |
| hash_1-O1-O2 | equivalent | 37.86 |  |
| pack_1-O1-O2 | equivalent | 37.55 |  |
| unpack_1-O1-O2 | equivalent | 37.19 |  |
| rounding_1-O1-O2 | equivalent | 27.31 |  |
| clamp_3-O1-O2 | equivalent | 28.81 |  |
