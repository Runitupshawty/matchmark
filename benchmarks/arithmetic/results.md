# Arithmetic benchmark

111 of 120 pairs settled; 109 within 120 seconds.

Without branches or jumps: 104 pairs; 95 settled, 93 within 120 seconds.

With branches or jumps: 16 pairs; 16 settled, 16 within 120 seconds.

| Pair | Verdict | Seconds | Reason |
|---|---|---:|---|
| popcount__sums-vs-popcount__subtract | equivalent | 62.74 |  |
| popcount__sums-vs-popcount__bytes | equivalent | 75.39 |  |
| popcount__subtract-vs-popcount__bytes | equivalent | 19.78 |  |
| parity__fold-vs-parity__count | unknown | 92.29 | In 1010829 trial runs both sides gave the same results. A SAT solver found that no input can differ, but that is not yet a proof that Lean's kernel can check. Left to prove: (((((a0 >>> 16 ^^^ a0) >>… |
| parity__fold-vs-parity__nibble | equivalent | 12.62 |  |
| parity__count-vs-parity__nibble | unknown | 111.20 | In 9395963 trial runs both sides gave the same results. There is no proof that the results are always the same. A SAT solver named an input, but it shows no difference: the results are the same, or a… |
| through_lowest__xor-vs-through_lowest__or | equivalent | 17.14 |  |
| reverse__small-vs-reverse__large | equivalent | 33.03 |  |
| byteswap__groups-vs-byteswap__separate | equivalent | 12.61 |  |
| nibbleswap__mask-vs-nibbleswap__xor | equivalent | 15.18 |  |
| pairswap__mask-vs-pairswap__xor | equivalent | 13.57 |  |
| insert__or-vs-insert__sum | equivalent | 13.55 |  |
| highest__subtract-vs-highest__xor | equivalent | 20.72 |  |
| signed_byte__shift-vs-signed_byte__bias | equivalent | 12.95 |  |
| signed_half__shift-vs-signed_half__bias | equivalent | 12.83 |  |
| has_zero_byte__subtract-vs-has_zero_byte__add | equivalent | 13.97 |  |
| power_two__compare-vs-power_two__bits | equivalent | 15.03 |  |
| at_most_one__compare-vs-at_most_one__bits | equivalent | 12.63 |  |
| equal_bytes__subtract-vs-equal_bytes__add | equivalent | 13.20 |  |
| pack_bytes__or-vs-pack_bytes__sum | equivalent | 13.10 |  |
| pack_bytes__or-vs-pack_bytes__xor | equivalent | 12.68 |  |
| pack_bytes__sum-vs-pack_bytes__xor | equivalent | 12.79 |  |
| pack_halves__or-vs-pack_halves__sum | equivalent | 12.00 |  |
| extract_signed__shift-vs-extract_signed__mask | equivalent | 16.07 |  |
| rotate__shifts-vs-rotate__split | equivalent | 26.89 |  |
| different_bits__fold-vs-different_bits__compare | equivalent | 13.34 |  |
| adjacent_swap__mask-vs-adjacent_swap__xor | equivalent | 13.84 |  |
| swap_byte_pairs__mask-vs-swap_byte_pairs__xor | equivalent | 15.63 |  |
| odd_parity__fold-vs-odd_parity__nibble | equivalent | 12.98 |  |
| ungray__cascade-vs-ungray__sum_groups | timeout | 150.02 | no answer after 150 seconds |
| bit_difference_count__subtract-vs-bit_difference_count__sums | equivalent | 65.55 |  |
| fill_below__or-vs-fill_below__add | equivalent | 36.40 |  |
| clear_lowest__and-vs-clear_lowest__nonzero | equivalent | 13.42 |  |
| lowest__negative-vs-lowest__nonzero | equivalent | 17.51 |  |
| min__compare-vs-min__mask | equivalent | 14.21 |  |
| max__compare-vs-max__mask | equivalent | 14.42 |  |
| average__split-vs-average__halves | equivalent | 25.41 |  |
| average__split-vs-average__subtract | equivalent | 27.07 |  |
| average__halves-vs-average__subtract | equivalent | 61.44 |  |
| ceilavg__split-vs-ceilavg__halves | equivalent | 28.14 |  |
| ceilavg__split-vs-ceilavg__add | equivalent | 25.28 |  |
| ceilavg__halves-vs-ceilavg__add | equivalent | 51.90 |  |
| absolute__xor-vs-absolute__add | equivalent | 18.29 |  |
| nonzero__compare-vs-nonzero__bits | equivalent | 12.39 |  |
| iszero__compare-vs-iszero__bits | equivalent | 12.39 |  |
| equal__compare-vs-equal__bits | equivalent | 14.87 |  |
| unequal__compare-vs-unequal__bits | equivalent | 14.85 |  |
| positive__compare-vs-positive__bits | equivalent | 13.49 |  |
| nonpositive__compare-vs-nonpositive__bits | equivalent | 13.58 |  |
| satadd__branch-vs-satadd__mask | equivalent | 13.43 |  |
| satsub__branch-vs-satsub__mask | equivalent | 13.45 |  |
| absdiff__branch-vs-absdiff__mask | equivalent | 29.82 |  |
| signedavg__split-vs-signedavg__biased | equivalent | 16.92 |  |
| signedceilavg__split-vs-signedceilavg__biased | equivalent | 17.81 |  |
| lessthan__compare-vs-lessthan__carry | equivalent | 14.08 |  |
| lessthan__compare-vs-lessthan__borrow | equivalent | 14.73 |  |
| lessthan__carry-vs-lessthan__borrow | equivalent | 14.63 |  |
| atmost__compare-vs-atmost__carry | equivalent | 15.90 |  |
| atmost__compare-vs-atmost__borrow | equivalent | 15.73 |  |
| atmost__carry-vs-atmost__borrow | equivalent | 13.20 |  |
| signedless__compare-vs-signedless__bits | equivalent | 13.12 |  |
| at_least__compare-vs-at_least__carry | equivalent | 13.32 |  |
| at_least__compare-vs-at_least__borrow | equivalent | 13.57 |  |
| at_least__carry-vs-at_least__borrow | equivalent | 13.13 |  |
| greater__compare-vs-greater__carry | equivalent | 12.93 |  |
| greater__compare-vs-greater__borrow | equivalent | 13.13 |  |
| greater__carry-vs-greater__borrow | equivalent | 12.74 |  |
| signedatmost__compare-vs-signedatmost__bits | equivalent | 13.01 |  |
| signedgreater__compare-vs-signedgreater__bits | equivalent | 12.71 |  |
| signedatleast__compare-vs-signedatleast__bits | equivalent | 13.21 |  |
| signed_satadd__branch-vs-signed_satadd__mask | equivalent | 14.83 |  |
| signed_satsub__branch-vs-signed_satsub__mask | equivalent | 14.89 |  |
| minthree__nested-vs-minthree__mask | equivalent | 23.96 |  |
| maxthree__nested-vs-maxthree__mask | equivalent | 26.80 |  |
| clamp__nested-vs-clamp__mask | equivalent | 31.92 |  |
| sign__compare-vs-sign__bits | equivalent | 15.09 |  |
| round_up__add-vs-round_up__delta | equivalent | 15.21 |  |
| mul15__subtract-vs-mul15__factor | equivalent | 128.82 |  |
| hash33__direct-vs-hash33__split | equivalent | 95.23 |  |
| div3__compare-vs-div3__multiply | unknown | 114.74 | In 4203743 trial runs both sides gave the same results. There is no proof that the results are always the same. Left to prove: (((((if BitVec.ult (if BitVec.ult (a0 - ((((a0 >>> 2 + a0 >>> 4) >>> 4 +… |
| div3__compare-vs-div3__other_scale | unknown | 114.35 | In 3760402 trial runs both sides gave the same results. There is no proof that the results are always the same. Left to prove: (((((if BitVec.ult (if BitVec.ult (a0 - ((((a0 >>> 2 + a0 >>> 4) >>> 4 +… |
| div3__multiply-vs-div3__other_scale | unknown | 107.86 | In 3798364 trial runs both sides gave the same results. There is no proof that the results are always the same. Left to prove: ((a0 - ((((a0 >>> 2 + a0 >>> 4) >>> 4 + (a0 >>> 2 + a0 >>> 4)) >>> 8 + (… |
| rem3__compare-vs-rem3__multiply | unknown | 120.12 | In 2175845 trial runs both sides gave the same results. There is no proof that the results are always the same. The search stopped: the proof was not finished after 20 seconds |
| mean_fixed__split-vs-mean_fixed__bits | equivalent | 16.53 |  |
| mean_fixed__split-vs-mean_fixed__subtract | equivalent | 21.89 |  |
| mean_fixed__bits-vs-mean_fixed__subtract | equivalent | 22.57 |  |
| carry_sum__compare-vs-carry_sum__bits | equivalent | 18.26 |  |
| carry_sum__compare-vs-carry_sum__alternate | equivalent | 21.05 |  |
| carry_sum__bits-vs-carry_sum__alternate | equivalent | 23.32 |  |
| round_nearest__add-vs-round_nearest__delta | equivalent | 14.92 |  |
| checksum16__fold-vs-checksum16__subtract | equivalent | 30.51 |  |
| scale_three_quarters__subtract-vs-scale_three_quarters__split | equivalent | 79.64 |  |
| signed_div8__bias-vs-signed_div8__magnitude | equivalent | 27.60 |  |
| signed_div8__bias-vs-signed_div8__remainder | equivalent | 23.80 |  |
| signed_div8__magnitude-vs-signed_div8__remainder | equivalent | 66.90 |  |
| saturate_byte__compare-vs-saturate_byte__mask | equivalent | 14.68 |  |
| scale_half_up__split-vs-scale_half_up__negate | equivalent | 20.93 |  |
| fold_byte__sum-vs-fold_byte__halves | equivalent | 127.96 |  |
| signed_rem8__divide-vs-signed_rem8__magnitude | equivalent | 14.44 |  |
| abs_distance_fixed__compare-vs-abs_distance_fixed__mask | equivalent | 21.12 |  |
| abs_distance_fixed__compare-vs-abs_distance_fixed__borrow | equivalent | 17.79 |  |
| abs_distance_fixed__mask-vs-abs_distance_fixed__borrow | equivalent | 16.18 |  |
| round_away_zero__bias-vs-round_away_zero__magnitude | equivalent | 32.97 |  |
| weighted_mean__split-vs-weighted_mean__difference | equivalent | 79.14 |  |
| weighted_mean__split-vs-weighted_mean__halves | timeout | 150.02 | no answer after 150 seconds |
| weighted_mean__difference-vs-weighted_mean__halves | timeout | 150.02 | no answer after 150 seconds |
| checksum32__compare-vs-checksum32__bits | equivalent | 21.45 |  |
| checksum32__compare-vs-checksum32__alternate | equivalent | 18.93 |  |
| checksum32__bits-vs-checksum32__alternate | equivalent | 22.17 |  |
| crc_two__steps-vs-crc_two__combined | equivalent | 18.39 |  |
| bittrick_1-O1-O2 | equivalent | 14.37 |  |
| byteorder_1-O1-O2 | equivalent | 13.93 |  |
| checksums_1-O1-O2 | equivalent | 12.56 |  |
| compare_1-O1-O2 | equivalent | 12.29 |  |
| fixed_1-O1-O2 | equivalent | 13.26 |  |
| hash_1-O1-O2 | equivalent | 13.06 |  |
| pack_1-O1-O2 | equivalent | 14.90 |  |
| unpack_1-O1-O2 | equivalent | 15.03 |  |
| rounding_1-O1-O2 | equivalent | 15.71 |  |
| clamp_3-O1-O2 | equivalent | 12.93 |  |
