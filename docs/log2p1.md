# `mathri_log2p1_*`: binary64 `log2(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `log2p1` | (0, π/2] | 109 / 34.4 | 107 / 34.6 | 107 / 34.5 | 107 / 34.5 |
| | All (log-uniform) | 76.5 / 27.5 | 77.1 / 27.3 | 77.0 / 27.3 | 76.9 / 27.3 |
| Metallic `log2p1` | (0, π/2] | 61.0 / 20.4 | 61.0 / 21.3 | 61.1 / 20.4 | 61.1 / 21.4 |
| | All (log-uniform) | 90.6 / 60.0 | 90.4 / 59.5 | 90.5 / 59.6 | 90.5 / 59.8 |
| pxfm `f_log2p1` | (0, π/2] | 59.8 / 18.6 | 59.9 / 18.5 | 59.9 / 18.6 | 59.7 / 18.5 |
| | All (log-uniform) | 54.9 / 20.7 | 55.0 / 20.6 | 55.0 / 20.6 | 55.0 / 20.7 |
| `mathri_log2p1_cr` | (0, π/2] | 48.9 / 11.8<br>(60.6 / 17.1) | 60.9 / 21.5<br>(74.8 / 17.2) | 60.9 / 21.5<br>(74.8 / 17.2) | 60.9 / 21.5<br>(74.8 / 17.2) |
| | All (log-uniform) | 60.7 / 16.5<br>(69.3 / 18.7) | 132 / 126<br>(56.7 / 17.8) | 132 / 126<br>(56.6 / 17.8) | 136 / 132<br>(56.6 / 17.9) |
| `mathri_log2p1_cr_x2` | (0, π/2] | 65.2 / 10.4<br>(71.2 / 13.2) | 69.2 / 12.1<br>(83.4 / 15.6) | 69.2 / 12.1<br>(83.3 / 15.6) | 69.2 / 12.1<br>(83.3 / 15.6) |
| | All (log-uniform) | 79.7 / 20.5<br>(85.0 / 22.6) | 210 / 104<br>(76.2 / 18.1) | 213 / 104<br>(76.1 / 18.1) | 217 / 105<br>(76.1 / 18.1) |
| `mathri_log2p1_cr_x4` | (0, π/2] | 89.9 / 10.4<br>(101 / 12.8) | 99.9 / 13.7<br>(117 / 16.2) | 99.7 / 13.7<br>(117 / 16.1) | 99.9 / 13.6<br>(117 / 16.2) |
| | All (log-uniform) | 113 / 17.8<br>(125 / 21.2) | 328 / 79.2<br>(117 / 19.9) | 328 / 79.5<br>(117 / 19.7) | 339 / 78.7<br>(118 / 19.8) |
| `mathri_log2p1_cr_x8` | (0, π/2] | 103 / 10.4<br>(123 / 12.1) | 125 / 12.5<br>(143 / 14.4) | 125 / 12.6<br>(142 / 14.3) | 124 / 12.4<br>(143 / 14.3) |
| | All (log-uniform) | 165 / 18.2<br>(199 / 21.6) | 458 / 55.8<br>(181 / 19.0) | 459 / 55.8<br>(181 / 19.0) | 471 / 56.1<br>(182 / 19.1) |
| `mathri_log2p1_p0` | (0, π/2] | 48.1 / 9.0<br>(59.7 / 13.8) | 69.2 / 19.6<br>(80.8 / 14.7) | 68.8 / 19.6<br>(80.8 / 14.7) | 69.1 / 19.6<br>(80.9 / 14.7) |
| | All (log-uniform) | 28.1 / 13.0<br>(32.8 / 14.0) | 48.9 / 15.2<br>(62.8 / 15.5) | 48.8 / 15.3<br>(62.8 / 15.4) | 48.8 / 15.2<br>(62.8 / 15.4) |
| `mathri_log2p1_p0_x2` | (0, π/2] | 55.9 / 8.3<br>(61.6 / 10.5) | 70.8 / 10.1<br>(84.5 / 12.8) | 70.8 / 10.1<br>(84.6 / 12.8) | 70.8 / 10.1<br>(84.4 / 12.8) |
| | All (log-uniform) | 55.9 / 16.0<br>(59.7 / 17.1) | 74.5 / 16.4<br>(74.5 / 16.0) | 74.6 / 16.4<br>(74.8 / 16.1) | 74.8 / 16.4<br>(74.6 / 16.1) |
| `mathri_log2p1_p0_x4` | (0, π/2] | 79.9 / 8.4<br>(89.2 / 10.5) | 101 / 11.1<br>(125 / 14.6) | 101 / 11.0<br>(125 / 14.6) | 101 / 11.1<br>(125 / 14.6) |
| | All (log-uniform) | 87.6 / 11.9<br>(96.9 / 14.6) | 111 / 15.8<br>(128 / 18.2) | 111 / 15.8<br>(127 / 17.8) | 111 / 15.7<br>(129 / 18.1) |
| `mathri_log2p1_p0_x8` | (0, π/2] | 103 / 8.9<br>(109 / 10.0) | 135 / 11.3<br>(152 / 13.5) | 135 / 11.3<br>(152 / 13.6) | 135 / 11.4<br>(152 / 13.7) |
| | All (log-uniform) | 128 / 11.8<br>(132 / 13.9) | 178 / 16.5<br>(188 / 18.4) | 178 / 16.5<br>(188 / 18.4) | 176 / 16.5<br>(188 / 18.3) |
| `mathri_log2p1_p4` | (0, π/2] | 41.7 / 8.0<br>(—) | 68.8 / 19.6<br>(—) | 68.9 / 19.6<br>(—) | 69.1 / 19.6<br>(—) |
| | All (log-uniform) | 26.1 / 12.4<br>(—) | 48.7 / 15.2<br>(—) | 48.9 / 15.2<br>(—) | 48.8 / 15.2<br>(—) |
| `mathri_log2p1_p4_x2` | (0, π/2] | 53.1 / 6.8<br>(—) | 70.8 / 10.1<br>(—) | 70.8 / 10.1<br>(—) | 70.7 / 10.1<br>(—) |
| | All (log-uniform) | 56.1 / 15.4<br>(—) | 73.9 / 16.4<br>(—) | 74.0 / 16.4<br>(—) | 74.5 / 16.4<br>(—) |
| `mathri_log2p1_p4_x4` | (0, π/2] | 71.6 / 6.7<br>(—) | 101 / 10.9<br>(—) | 101 / 11.0<br>(—) | 101 / 11.0<br>(—) |
| | All (log-uniform) | 81.2 / 10.7<br>(—) | 111 / 15.7<br>(—) | 111 / 15.6<br>(—) | 110 / 15.7<br>(—) |
| `mathri_log2p1_p4_x8` | (0, π/2] | 89.0 / 7.3<br>(—) | 136 / 11.4<br>(—) | 136 / 11.3<br>(—) | 135 / 11.4<br>(—) |
| | All (log-uniform) | 110 / 9.9<br>(—) | 176 / 16.4<br>(—) | 176 / 16.3<br>(—) | 175 / 16.4<br>(—) |
| `mathri_log2p1_p5` | (0, π/2] | 58.2 / 8.5<br>(53.6 / 9.6) | 68.8 / 19.2<br>(80.6 / 14.7) | 68.9 / 19.3<br>(80.5 / 14.7) | 68.6 / 19.3<br>(80.5 / 14.7) |
| | All (log-uniform) | 28.4 / 13.3<br>(29.5 / 12.9) | 48.8 / 15.2<br>(62.0 / 15.7) | 48.9 / 15.2<br>(61.9 / 15.7) | 49.0 / 15.2<br>(61.9 / 15.7) |
| `mathri_log2p1_p5_x2` | (0, π/2] | 53.9 / 6.8<br>(58.5 / 8.6) | 68.4 / 9.8<br>(84.5 / 12.8) | 68.5 / 9.8<br>(84.4 / 12.8) | 68.5 / 9.8<br>(84.5 / 12.8) |
| | All (log-uniform) | 59.3 / 16.1<br>(57.3 / 15.8) | 72.1 / 16.3<br>(74.3 / 16.2) | 72.5 / 16.2<br>(74.3 / 16.3) | 72.8 / 16.2<br>(74.6 / 16.2) |
| `mathri_log2p1_p5_x4` | (0, π/2] | 75.3 / 7.2<br>(83.3 / 8.6) | 101 / 11.1<br>(125 / 14.7) | 101 / 11.0<br>(125 / 14.7) | 101 / 11.1<br>(125 / 14.7) |
| | All (log-uniform) | 87.1 / 11.8<br>(88.8 / 11.8) | 111 / 15.6<br>(128 / 17.8) | 111 / 15.6<br>(127 / 17.8) | 111 / 15.6<br>(128 / 17.7) |
| `mathri_log2p1_p5_x8` | (0, π/2] | 84.9 / 7.0<br>(101 / 8.4) | 126 / 10.8<br>(154 / 13.8) | 126 / 10.8<br>(154 / 13.8) | 126 / 10.8<br>(154 / 13.8) |
| | All (log-uniform) | 112 / 10.9<br>(118 / 11.3) | 168 / 15.9<br>(190 / 18.5) | 168 / 15.9<br>(190 / 18.5) | 167 / 15.9<br>(190 / 18.7) |
| `mathri_log2p1_p12` | (0, π/2] | 39.6 / 8.0<br>(50.1 / 9.1) | 69.0 / 19.5<br>(80.6 / 14.7) | 69.1 / 19.6<br>(80.6 / 14.7) | 69.0 / 19.5<br>(80.5 / 14.7) |
| | All (log-uniform) | 25.3 / 12.5<br>(28.5 / 12.9) | 48.8 / 15.2<br>(61.9 / 15.7) | 48.8 / 15.2<br>(61.9 / 15.6) | 48.8 / 15.2<br>(61.9 / 15.7) |
| `mathri_log2p1_p12_x2` | (0, π/2] | 50.3 / 6.5<br>(54.8 / 8.2) | 70.8 / 10.1<br>(84.4 / 12.8) | 70.8 / 10.1<br>(84.4 / 12.8) | 70.8 / 10.0<br>(84.4 / 12.8) |
| | All (log-uniform) | 52.2 / 15.4<br>(54.8 / 15.8) | 75.1 / 16.4<br>(74.8 / 16.0) | 75.2 / 16.5<br>(75.0 / 16.1) | 74.4 / 16.5<br>(74.8 / 16.0) |
| `mathri_log2p1_p12_x4` | (0, π/2] | 69.6 / 6.4<br>(80.0 / 8.4) | 101 / 10.9<br>(125 / 14.7) | 101 / 11.0<br>(125 / 14.7) | 101 / 11.0<br>(125 / 14.7) |
| | All (log-uniform) | 79.8 / 10.5<br>(86.2 / 11.5) | 110 / 15.7<br>(127 / 17.7) | 111 / 15.6<br>(127 / 17.8) | 110 / 15.6<br>(127 / 17.8) |
| `mathri_log2p1_p12_x8` | (0, π/2] | 85.5 / 7.2<br>(98.3 / 8.2) | 135 / 11.4<br>(154 / 13.8) | 135 / 11.3<br>(154 / 13.7) | 136 / 11.3<br>(154 / 13.7) |
| | All (log-uniform) | 111 / 9.9<br>(116 / 11.0) | 176 / 16.4<br>(191 / 18.6) | 176 / 16.4<br>(190 / 18.6) | 177 / 16.4<br>(190 / 18.6) |
| `mathri_log2p1_p28` | (0, π/2] | 35.2 / 6.7<br>(38.9 / 7.0) | 68.4 / 19.3<br>(80.5 / 14.7) | 68.3 / 19.1<br>(80.6 / 14.7) | 68.2 / 19.2<br>(80.5 / 14.7) |
| | All (log-uniform) | 24.7 / 12.6<br>(26.9 / 13.0) | 48.9 / 15.1<br>(62.7 / 15.8) | 48.8 / 15.2<br>(62.7 / 15.8) | 48.8 / 15.1<br>(62.8 / 15.8) |
| `mathri_log2p1_p28_x2` | (0, π/2] | 40.6 / 4.7<br>(45.1 / 5.2) | 68.5 / 9.8<br>(82.8 / 12.8) | 68.5 / 9.8<br>(82.8 / 12.8) | 68.4 / 9.8<br>(82.7 / 12.8) |
| | All (log-uniform) | 55.1 / 15.4<br>(57.4 / 15.7) | 72.3 / 16.2<br>(74.7 / 16.0) | 72.6 / 16.2<br>(74.8 / 15.9) | 72.6 / 16.1<br>(74.5 / 16.0) |
| `mathri_log2p1_p28_x4` | (0, π/2] | 61.8 / 5.2<br>(68.7 / 5.8) | 101 / 11.1<br>(125 / 14.7) | 101 / 11.1<br>(125 / 14.7) | 101 / 11.1<br>(125 / 14.7) |
| | All (log-uniform) | 78.3 / 10.4<br>(82.8 / 10.9) | 110 / 15.5<br>(127 / 17.8) | 110 / 15.7<br>(127 / 17.7) | 110 / 15.5<br>(127 / 17.8) |
| `mathri_log2p1_p28_x8` | (0, π/2] | 66.9 / 5.1<br>(73.2 / 5.5) | 126 / 10.8<br>(152 / 13.5) | 126 / 10.8<br>(151 / 13.5) | 126 / 10.8<br>(151 / 13.5) |
| | All (log-uniform) | 95.3 / 8.9<br>(101 / 9.5) | 167 / 15.9<br>(188 / 18.5) | 166 / 15.8<br>(188 / 18.5) | 167 / 15.8<br>(187 / 18.5) |
| `mathri_log2p1_in` | (0, π/2] | 52.2 / 13.2<br>(68.8 / 17.0) | 144 / 144<br>(97.0 / 20.6) | 144 / 144<br>(96.9 / 20.6) | 144 / 144<br>(97.0 / 20.6) |
| | All (log-uniform) | 64.8 / 18.2<br>(71.0 / 20.3) | 145 / 144<br>(78.9 / 20.7) | 145 / 144<br>(78.9 / 20.7) | 145 / 144<br>(78.9 / 20.8) |
| `mathri_log2p1_in_x2` | (0, π/2] | 59.5 / 11.9<br>(65.7 / 14.8) | 162 / 81.7<br>(96.3 / 22.1) | 162 / 82.0<br>(96.2 / 22.1) | 163 / 81.8<br>(96.3 / 22.1) |
| | All (log-uniform) | 73.9 / 21.4<br>(78.1 / 23.6) | 169 / 85.0<br>(90.3 / 25.1) | 169 / 85.0<br>(90.6 / 25.2) | 170 / 84.9<br>(90.2 / 25.2) |
| `mathri_log2p1_in_x4` | (0, π/2] | 84.4 / 11.8<br>(94.0 / 14.1) | 182 / 45.2<br>(151 / 21.9) | 182 / 45.2<br>(151 / 21.9) | 182 / 45.4<br>(151 / 21.8) |
| | All (log-uniform) | 108 / 19.0<br>(124 / 23.0) | 204 / 51.0<br>(161 / 28.6) | 204 / 51.0<br>(162 / 28.7) | 204 / 50.9<br>(162 / 28.8) |
| `mathri_log2p1_in_x8` | (0, π/2] | 101 / 11.6<br>(120 / 13.5) | 234 / 28.6<br>(186 / 21.5) | 235 / 28.7<br>(186 / 21.4) | 233 / 28.4<br>(186 / 21.5) |
| | All (log-uniform) | 166 / 19.2<br>(200 / 22.8) | 281 / 34.4<br>(269 / 31.7) | 279 / 34.3<br>(269 / 31.6) | 281 / 34.4<br>(268 / 31.8) |

An earlier scratch run in round-to-nearest, in ns on `x` uniform in `[-0.75, 4)`, put CORE-MATH's `cr_log2p1` at 28.1 / 5.9 against `mathri_log2p1_p0` at 23.4 / 4.4 (27.6 / 6.6).

## Programs

### The kernel of `cr`, `p0`, `p4` (`p5`), `p12` and `in`

`mathri_log2p1_cr`, `_p0` and `_in` for `2^-23 ≤ |x| < 2^1019`, `x > -1`, and `_p4`, `_p12` from `2^-26` on, run the kernel described in [log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in), on the tables of the fast path of `log2_cr`. Where a test fails, and on the other inputs, but for the arms for tiny inputs described there, they call the older programs of the sections below (`…Inst`), whole, as cold functions; the middle tiers call the older `p0`.

| | with FMA | without FMA | |
|---|---|---|---|
| `mathri_log2p1_cr` | `Mathri.Log2p1.F64.CR.Gen.cr` | `Mathri.Log2p1.F64.CR.NoFma.cr` | `Log2p1Spec64CR`, under the axiom of the slow path |
| `mathri_log2p1_p0` | `Mathri.Log2p1.F64.P0.Gen.p0` | `Mathri.Log2p1.F64.P0.NoFma.p0` | `Log2p1Spec64 … 0`, no axiom |
| `mathri_log2p1_p4` | `Mathri.Log2p1.F64.P4.Gen.p4` | — | `Log2p1Spec64 … 4`, no axiom |
| `mathri_log2p1_p5` | (work version, below) | `Mathri.Log2p1.F64.P5.NoFma.p5` | `Log2p1Spec64 … 5`, no axiom |
| `mathri_log2p1_p12` | `Mathri.Log2p1.F64.P12.Gen.p12` | `Mathri.Log2p1.F64.P12.NoFma.p12` | `Log2p1Spec64 … 12`, no axiom |
| `mathri_log2p1_in` | `Mathri.Log2p1.F64.IN.Gen.fast` | `Mathri.Log2p1.F64.IN.NoFma.fast` | `Log2p1Spec64In`, under the axiom of the slow path |

The program of `cr` with FMA before this kernel is the work version `mathri_log2p1_cr_base2`.

The programs on the kernel of `cr` (`cr`, `p0`, `p4` or `p5`, `p12`, `in`) were tested on x86-64, through the printed C, against MPFR: 9.4 million inputs in the domain with FMA and as many without, over `[0, π/2]`, `(-1, 0)`, near `-1`, `±2^-32 … 2^57`, any word, the boundaries of the cells, the ends of the branches (from `2^-1023` to `2^1023`), tiny inputs and `2^k - 1`, `10^k - 1` with their neighbours. No wrong result of `cr`, no wrong end of `in`, no lane of x2, x4 or x8 different from the scalar function, and `p0`, the middle tiers and `in` equal in RD, RU and RZ to RN (one input in 64). The scalar functions raise invalid, divide-by-zero, overflow and underflow on the same inputs as the programs they replace, on every input of the test. The largest errors seen are 6.16 ulp for the quartic and 703 for the cubic. `cr` was tested in RD, RU and RZ on the same inputs (the directed modes run `in`), the lanes of its SPMD versions too: no wrong result, and the flags of the older program.

### `mathri_log2p1_p28` (FMA) and its FMA-free variant

The program of `mathri_log1p_p28` ([log1p.md](log1p.md), `Mathri/Log1p/F64/PnFn.lean`) around the
kernel of `mathri_log2_p26`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):
                        the fast path of mathri_log2_p26 on X = RN(1 + x)
    otherwise:          mathri_log2p1_p0

* `log2_p26`'s fast path (`Mathri.Log2.F64.PnFn`, data `P2`, `Q2` of `Mathri.Log2.F64.P26.Data`;
  without FMA `Mathri.Log2.F64.P26.NoFma.Fn`) is within `2^26` ulp of `log2 X`. Dropping `T`
  (`X + T = 1 + x`) moves `log2 X` by at most `2^-51/ln 2 ≤ 2^-50`, while `|log2(1 + x)| ≥ 2^-21`;
  with `ulp(log2 X) ≤ 2^-52·|log2 X|`, the result is within `2^-25·|log2(1 + x)| ≤ 2^28·ulp`
  (`Mathri.Log2p1.l2p1_64_fast`, `l2p1_64F_spec`, `Mathri/Log2p1/F64/PnSpec.lean`).
* Faster than `p0`: no division `T/X`, and the short kernel in place of `log2_p0`'s double-double.
* `Mathri.Log2p1.F64.P28.Gen.p28` and `p28NoFma`: `Log2p1Spec64 fn.run 28`, with no axiom.

### `mathri_log2p1_p5` (FMA) and its FMA-free variant

The program with FMA is a work version now (`p4` is faster and closer), and the FMA-free one of this section is no longer printed: `P5.NoFma.p5` above replaces it.

`Mathri/Log2p1/F64/P5/Fn.lean`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (the test of p28):
                        X + T = 1 + x exactly           Mathri.Log1p.log1pT, as p0
                        c = T/X
                        fma(c, K, L(X))                 L: the fast path of mathri_log2_p3
    otherwise:          mathri_log2p1_p0

* `K = RN(1/log 2)`. Without FMA, `L` is the FMA-free fast path of `mathri_log2_p3`
  (`Mathri.Log2.lr3nFast`) and the end is `RN(RN(c·K) + L(X))`.
* Error (`Mathri/Log2p1/F64/P5/Spec.lean`): `log2(1 + x) = log2 X + log2(1 + T/X)`, and with
  `|T/X| ≤ 2^-52` the second term is `c·K` up to `2^-100` (`l2p5_pre`). `L` is within
  `2^3·ulp(log2 X) ≤ 2^-49·|log2 X|`; with `|log2(1 + x)| ≥ 2^-21` and the last rounding the
  result is within `2^-48·|log2(1 + x)| ≤ 2^5·ulp` (`l2p5_post`). The shell is p28's
  (`Mathri.Log2p1.l2p1_64Shell_spec`).
* Faster than `p0`: `log2_p3`'s kernel (one table, a degree-6 polynomial, no double-double) instead
  of `log2_p0`'s, at the cost of `p0`'s Fast2Sum, the division and one FMA.
* `Mathri.Log2p1.F64.P5.Gen.p5` and `p5NoFma`: `Log2p1Spec64 fn.run 5`, with no axiom.

### `mathri_log2p1_p0`

The slow path of `mathri_log2p1_p0`, its whole program before the kernel above: faithful with no axiom, with FMA (`Mathri.Log2p1.F64.P0.Inst.certified`) and its
FMA-free variant under the same name (`noFma`), a program of its own. Both are proved in
round-to-nearest; for the other modes see [Directed rounding modes](#directed-rounding-modes).

The shell (`Mathri/Log2p1/F64/Shell.lean`), on the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-56                         x·K                        K = RN(1/ln 2); ±0 give ±0
    ax < 2^-40                         p + (e + x·(Kl + x·K2))    p = RN(x·K), e = x·K - p exactly
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                           h + (l + c·K)              c = RN(T/X)
      +∞                               +∞
      +NaN                             NaN
    x = -1                             -∞                         divide-by-zero
    otherwise (x < -1, -∞, -NaN)       NaN                        invalid

`K + Kl` is a double-double of `1/ln 2`, `K2 = -K/2`; `e` is an FMA, or Dekker's product without
FMA (`Mathri.F64.fmsN`). The domain test `-1 < x < +∞` is one comparison on the word: the branch
`ux < 0xbff0…` after the small arms, then `ax < 0x7ff0…`.

The main arm writes `1 + x = X + T` exactly (`Mathri.Log1p.log1pT`, shared with
`mathri_log1p_p0`), `|T| ≤ 2^-52·X`, and takes `(h, l)`, `h + l ≈ log2 X`, from the kernel of
`mathri_log2_p0` (`Mathri.Log2.l64pKer`, without FMA `l64nKer`) on `X`, which is normal: no scaling.
Then `log2(1 + x) = log2 X + log2(1 + T/X)`, and the second term is `c·K` up to `2^-102`. From
`|x| ≥ 2^1022` on, `T/X` would underflow and raise a spurious underflow: the program takes `c = 0`
there (`T` replaced by `+0`), off by `2^-1022` at most.

#### Proof (`Mathri/Log2p1/F64/P0/`)

* `Err.lean`: `|x| < 2^-56` (`tiny_spec`): `x·K` is within `2^-54.4·|log2(1 + x)|` of it before its
  rounding. `|x| < 2^-40` (`small_spec`): the series to degree 2 (`Mathri.Log2p1.log_one_add_taylor2`),
  and every rounding, within `2^-79·|x|` before the last rounding.
* `Main.lean` (`main_spec`): the kernel's bound `(1.1·2^-55 + 2^-80)·|log2 X|`
  (`Mathri.Log2.l64MainB_spec`), `|l| ≤ 2^-7·|log2 X|`, and `|log2(1 + x)| ≥ 2^-41` for
  `|x| ≥ 2^-40`: within `0.57·2^-54·|log2(1 + x)|` before the last rounding.
* `Spec.lean` (`lp0F_faithful`): the shell's special inputs (`lpShell64_ends`) and the arms on a
  finite nonzero `x > -1` (`lpShell64_dom`); a value within `|y|/2^54` of `y` rounds to a faithful
  result (`lp_faith`).

The constants `K`, `Kl`, `K2` are checked against the 300-bit enclosure of `ln 2` of the binary64
`log2` (`Mathri.Log2p1.kConsts`).

#### Flags

Against CORE-MATH's `cr_log2p1` (scalar, 10^6 inputs: specials, `2^k - 1`, subnormal, tiny,
below 1, any word): the same flags except the missing inexact at `x = ±2^k` below `2^-56`, where
`x·K` is exact (as `mathri_log1p_p0` returns `x` there, exact).

## Directed rounding modes

With FMA and `|x| < 2^1000`, `log2p1` runs another program in the caller's mode ([`Mathri/Log1p/F64/AnyMode/`](../Mathri/Log1p/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), shared by the three functions: the kernel that [`log2_cr`](log.md#directed-rounding-modes) uses there, on `x` itself below 2<sup>-8</sup> and otherwise on `u = 1 + x` rounded, with `(1 + x - u)/u` added to the low part. Below 2<sup>-56</sup> the result comes from `x/ln b` alone. The `pN` return a faithful sum and `cr` the rounded one if its test decides; fewer than 0.2% of the inputs fail, except near exact results. They take the end of `mathri_log2p1_in` that the mode selects, in round-to-nearest.

Without FMA, `log2p1` runs the programs of the caller's mode of [`log1p`](log1p.md#directed-rounding-modes) in base 2 ([`Mathri/Log2p1/F64/AnyMode/NoFma/`](../Mathri/Log2p1/F64/AnyMode/NoFma/)).


## Correct rounding

The slow path of `mathri_log2p1_cr`, its whole program before the kernel above: correctly rounded in
round-to-nearest under the axiom
`Mathri.TMD.log2p1_tmd` (`Mathri/Log2p1/F64/CR/TMD.lean`), with FMA
(`Mathri.Log2p1.F64.CR.Inst.certified`) and its FMA-free variant under the same name (`noFma`). Both
run on the data of the binary64 `log2` (`Mathri.Log2.F64.Data`, `Mathri.Log2.F64.Inst`): its
kernel, its accurate path's table and polynomial. The directed modes come from the interval
version `mathri_log2p1_in` (below).

The TMD axioms are audited: `tools/tmd_log2p1.c` recomputes with MPFR every input of CORE-MATH's
`log2p1.wc` and its two neighbours, and `2^17` inputs around `0`, `-1/2`, `±2^-1022` and `2^13`
around each `2^n - 1`, `n ∈ [-53, 54]` (6,509,888 inputs): the closest to a midpoint is
`-0x1.005fba61a5614p-85`, at `2^-114.60·|log2(1 + x)|`; to a binary64,
`0x1.bde76c2db52fbp+91`, at `2^-112.37·|log2(1 + x)|`. Both axioms take `2^-118`.

### Program (`Mathri/Log2p1/F64/CR/Fn.lean`)

The shell of `p0` (`lpShell64`), with the arms

    ax < 2^-60     the small accurate path (a cold call), its result flagged for underflow
    ax < 2^-25     h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))), e = x·K - h exactly
    otherwise      X + T = 1 + x (`log1pT`), c = RN(T/X) (0 from 2^1022),
                   (h, l) = the kernel of `mathri_log2_cr` on X (`Mathri.Log2.l64KerN`),
                   l = RN(l + RN(c·K))

`K3 = RN(1/(3 ln 2))`. Both arms end with Ziv's test with `e = RN(h·2^-62)`: when
`RN(h + RN(l - e))` and `RN(h + RN(l + e))` have the same word, that is the result
(`Mathri.Log2p1.lp_ziv`, twice the margin of `log2`'s `2^-63`: the main arm rounds `l + c·K` once
more, `2^-65·|y|`). Otherwise the accurate path runs, as cold C functions on words:

* `log2p1_accurate_small(ux)`, for `|x| < 2^-8` (`accSIR`, `Mathri/Log2p1/F64/CR/{AccSmall,
  LinSmall,LinAccS}.lean`): `log2(1 + x) = x·P(x)` with `log2`'s 128-bit Horner (`l64Hor`) on
  `⌊|x|·2^128⌋` (an integer shift of the significand by the exponent), the product with the
  significand, and `c64Bits` plus the exponent of `x`; for subnormal `x`, `RN(x·C1/2^127)` on the
  words (`lpSub`), `C1 ≈ 2^127/ln 2`.
* `log2p1_accurate(T, X)`, from `2^-8` (`accMIR`, `Mathri/Log2p1/F64/CR/{AccMain,LinW,LinMain,
  LinAccM}.lean`): `log2`'s reduction of `X` (`l64AccRed`: `k`, the cell `j`, `Z`) applied to
  `X + T`: `w = (Z + T'')·R_j/2^128 - 1`, `T'' = T·R_j·2^(...)` truncated (`lpTq`, `lpW64`), so `w` is
  within `2^-120` of the reduced argument, then `log2`'s Horner, product, table sum and output
  (`l64M_spec`, `l64OutT_spec`). `lpTabOK` checks once more (by `decide +kernel`) that the cells
  of `log2`'s table keep `|z·R_j/2^43 - 1| ≤ 2^-8 - 2^-16` (the `T` term adds `2^-52`).

### Proof

* `FastSmall.lean` (`small_fast`): the series to degree 3 and every rounding, within about
  `2^-74·|x|`, against `|y| ≥ 1.44·|x|`.
* `FastMain.lean` (`main_fast`): the kernel's `37·2^-69·|log2 X|` (`Mathri.Log2.L64MainOK`), the
  rounding of `l + c·K` (`|l| ≤ 2^-12·|log2 X|`), and below `2^-100` from `c`: within
  `2^-63·|y|`, `|l| ≤ 2^-11·|y|`.
* `AccSmall.lean` (`lpAccS_spec`), `AccMain.lean` (`lpAccM_spec`): the accurate paths within
  `0.6·2^-119·|y|` (the main one's reduction in `AccRed.lean`, its error `lpAccM_err` in
  `AccErr.lean`), rounded by `round_eq_of_tmd64` under the axiom; `LinAccS.lean`,
  `LinAccM.lean`: the word programs compute them (`accSIR_spec`, `accMIR_spec`).
* `Spec.lean` (`lpCRF_cr`): the shell's special inputs and arms, Ziv's test on each arm; `±0` give
  `±0` through the small accurate path (`accSF_zero`).

Every module compiles within 10 s (`AccErr.lean` is the slowest, about 7 s).

### Tests and flags

Bit-exact against CORE-MATH's `cr_log2p1` in round-to-nearest, scalar and SPMD (x2, x4, x8), FMA
and FMA-free: every input of `log2p1.wc` (1,263,804) and `10^8` random inputs (any word, around
`0`, `-1`, `2^-60`, `2^-25`, `2^-8`, `2^n - 1`, subnormal, big): no difference. Flags against
CORE-MATH (10^6 inputs, as for `p0`): the same in round-to-nearest except an extra inexact at the
exact `x = 2^k - 1`, `k ∈ [-53, 52]` (allowed by Annex F as the README states).

Rough timings (scalar, round-to-nearest, ns per call, `x` uniform in `[-0.75, 4)`): `mathri_log2p1_cr` throughput 6.6 ns, latency 28.1 ns; its
FMA-free variant 9.3 and 29.3; CORE-MATH's `cr_log2p1` 4.6 and 21.7.

## Interval version

The slow path of `mathri_log2p1_in`, its whole program before the kernel above: `[lo, hi]` around `log2(1 + x)` with no binary64 strictly between
(`Log2p1Spec64In`) under the axiom `Mathri.TMD.log2p1_in_tmd`, with FMA
(`Mathri.Log2p1.F64.IN.Inst.certified`) and its FMA-free variant under the same name (`noFma`): the
directed modes of `mathri_log2p1_cr`. It runs in round-to-nearest, on the data of `cr`.

### Program (`Mathri/Log2p1/F64/IN/Fn.lean`)

`cr`'s shell (`lpShell64`) on each end, around arms that give `(c, e)`: `c` a binary64, `e` the
sign word of `log2(1 + x) - c`, turned into `[lo, hi]` by `endsSF(c, e)` (`Mathri.F64.EndsS`, as
`log2_in`):

    ax < 2^-60     c = the small accurate path, truncating (`log2p1_accurate_small_in`), e = bits(c)
    ax < 2^-25     cr's small arm (h, l); y = RN(h + l), d = (h - y) + l:
                   |y|·2^-62 < |d| → (y, bits(d)), else the small accurate path
    otherwise      X + T = 1 + x; X without fraction bits and T = ±0 (x = 2^n - 1):
                   c = (cvt(bits(X) >> 52) + 1) - 1024 = n, e = 0 → [n, n];
                   else cr's main arm (h, l') with the same test, else the small accurate path
                   below 2^-8 and `log2p1_accurate_in(T, X)` from there

`±0` give `[±0, ±0]` through the small accurate path; `-1` gives `[-∞, -∞]` (divide-by-zero),
`+∞` `[+∞, +∞]`, `x < -1`, `-∞` and NaN `[NaN, NaN]` (invalid). The test is `log2_in`'s: past
it `y` and `d` have the sign word of `log2(1 + x) - y` (`lpInFast_encl`). The accurate paths are
`cr`'s word programs with truncating outputs: the main one ends with `log2_in`'s `gFinZ`
(`lpAccMZ`), the small one with `log2_in`'s `gOutZ` and, for subnormal `x`, `⌊m·C1/2^128⌋` with
the sign (`lpAccSZ`); both are strict truncations (`Mathri.F64.TruncOK`), from which
`endsSF(c, bits(c))` is `[RZ, the next away from zero]`.

### Proof (`Mathri/Log2p1/F64/IN/`)

* `Fast.lean` (`lpInFast_encl`): `log2_in`'s test on `h + l` within `2^-63·|y|`, `|l| ≤ 2^-11·|y|`,
  `2^-61 ≤ |y| ≤ 2048` (`small_fast`, `main_fast` of `cr`).
* `Exact.lean`: `lp_exact` (`X` a power of two and `T = 0`: `log2`'s exact result on `X`,
  `Mathri.Log2.l64Pow2_spec`), `lp_notExact` (at `x = 2^n - 1` the test holds: below `2^53`,
  `X = RN(2^n)`, `T = 0`; from `2^53` every binary64 is even).
* `AccS.lean` (`lpAccSZ_spec`), `AccM.lean` (`lpAccMZ_spec`): `cr`'s bounds
  (`lpNormCoreZ`, without `cr`'s axiom; `LpMOK`) and the axiom give strict truncations
  (`ZOut.lean`: `Sin`'s truncated output for `N ∈ [2^180, 2^225)`); `LinS.lean`, `LinM.lean`: the
  word programs (`gAccSZ_spec`, `gAccMZ_spec`, `accSZF_spec`, `accMZF_spec`).
* `Spec.lean` (`lpInF_spec`, `lpInFn_spec`): the shell's special inputs and arms; past the test the
  ends are strict (`lp_strict`: the axiom off `2^n - 1`, `|y| ≥ 2^-61`); `log2p1In_strict` adds
  `±0` for `Mathri.Dir64`.

`#print axioms Mathri.Log2p1.F64.IN.Inst.certified` (and `noFma`): `propext`, `Classical.choice`,
`Quot.sound`, `Mathri.TMD.log2p1_in_tmd`. Every module compiles within 8 s.

Generic lemmas that could move out of the family: `lpInFast_encl` (`log2_in`'s
`l64InFast_encl` for `|y| ≥ 2^-61`), `ZOut.lean` (`Sin`'s truncated output for a wider `N`),
`truncOK_grid` (`AccS.lean`, a truncation on the subnormal grid).

### Tests

`~/scratch/c23/log2p1/in64` (the C printed from `Gen`, its guard dropped): every input of
`log2p1.wc`, both signs (2,527,602), the branch ends, `2^n - 1` and neighbours for `n ∈ [-53,
1023]`, and `10^8` random inputs (any word, tiny, the small arm, near `-1`, around `2^-8`, big,
subnormal, integers times powers of two): `lo` equals CORE-MATH's `cr_log2p1` in `FE_DOWNWARD`,
`hi` in `FE_UPWARD`, the end `MATHRI_RM_DIR` picks for round-toward-zero equals it in
`FE_TOWARDZERO`; MPFR on a mismatch (none); x2, x4, x8 equal to scalar; FMA and FMA-free: no
difference.

Rough timings (`bench.c`, scalar, no guard, ns per call, minimum of 300 passes over 4096 inputs,
two runs; U: uniform in `[-0.75, 4)`, W: `|x|` log-uniform in `[2^-30, 2^60]`, either sign):

| | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log2p1_in` (FMA) | 8.5 | 39.3 | 9.5 | 37.6 |
| `log2p1_in` (FMA-free) | 11.2 | 41.0 | 12.0 | 39.1 |
| CORE-MATH `cr_log2p1`, RD then RU | 99.9 | 99.1 | 95.2 | 94.5 |
