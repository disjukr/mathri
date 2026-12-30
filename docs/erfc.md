# `mathri_erfc_*`: binary64 `erfc`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `erfc` | [-π/2, π/2] | 82.5 / 31.8 | 82.6 / 31.8 | 82.6 / 31.9 | 82.4 / 31.9 |
| | All (log-uniform) | 33.5 / 20.2 | 33.4 / 20.4 | 33.6 / 20.3 | 33.6 / 20.3 |
| glibc `erfc` | [-π/2, π/2] | 72.8 / 34.0 | 72.8 / 34.1 | 72.9 / 34.1 | 72.8 / 34.0 |
| | All (log-uniform) | 27.8 / 23.7 | 27.8 / 23.9 | 27.5 / 24.1 | 27.7 / 23.8 |
| musl `erfc` | [-π/2, π/2] | 97.6 / 43.7 | 97.7 / 42.0 | 98.1 / 42.0 | 98.0 / 42.0 |
| | All (log-uniform) | 25.5 / 17.8 | 25.5 / 17.7 | 25.5 / 17.7 | 25.5 / 17.7 |
| CORE-MATH `erfc` | [-π/2, π/2] | 106 / 34.8 | 103 / 33.9 | 103 / 33.9 | 103 / 33.9 |
| | All (log-uniform) | 33.7 / 29.0 | 33.9 / 28.0 | 33.7 / 28.1 | 33.7 / 28.1 |
| GSL `gsl_sf_erfc` | [-π/2, π/2] | 82.5 / 33.1 | 82.3 / 33.2 | 82.6 / 33.0 | 82.5 / 33.0 |
| | All (log-uniform) | 33.4 / 21.8 | 33.5 / 21.7 | 33.3 / 21.6 | 33.6 / 21.6 |
| Cephes `erfc` | [-π/2, π/2] | 124 / 63.1 | 125 / 62.7 | 125 / 62.6 | 125 / 63.1 |
| | All (log-uniform) | 41.5 / 28.0 | 41.5 / 27.2 | 41.5 / 27.1 | 41.6 / 27.1 |
| Metallic `erfc` | [-π/2, π/2] | 160 / 87.6 | 158 / 81.8 | 158 / 82.4 | 158 / 82.1 |
| | All (log-uniform) | 98.1 / 85.9 | 92.5 / 66.5 | 92.7 / 66.6 | 92.5 / 66.4 |
| pxfm `f_erfc` | [-π/2, π/2] | 99.4 / 31.4 | 99.1 / 31.1 | 99.1 / 31.0 | 99.1 / 31.1 |
| | All (log-uniform) | 34.8 / 27.9 | 34.7 / 27.9 | 34.8 / 27.9 | 34.9 / 27.9 |
| `mathri_erfc_cr` | [-π/2, π/2] | 45.4 / 13.5<br>(58.5 / 18.4) | 95.4 / 31.5<br>(127 / 35.1) | 95.3 / 31.5<br>(127 / 35.0) | 95.5 / 31.4<br>(127 / 35.1) |
| | All (log-uniform) | 29.7 / 26.1<br>(29.9 / 26.2) | 29.1 / 25.4<br>(29.4 / 25.5) | 29.1 / 25.5<br>(29.2 / 25.6) | 29.1 / 25.5<br>(29.4 / 25.6) |
| `mathri_erfc_cr_x2` | [-π/2, π/2] | 60.7 / 14.1<br>(70.1 / 18.1) | 144 / 39.8<br>(172 / 47.0) | 144 / 39.8<br>(172 / 47.1) | 145 / 39.8<br>(172 / 47.1) |
| | All (log-uniform) | 56.5 / 21.5<br>(55.7 / 22.4) | 43.4 / 17.4<br>(44.5 / 17.9) | 43.4 / 17.5<br>(44.5 / 17.9) | 43.2 / 17.4<br>(44.4 / 17.9) |
| `mathri_erfc_cr_x4` | [-π/2, π/2] | 107 / 15.0<br>(114 / 17.9) | 225 / 41.5<br>(258 / 48.0) | 225 / 41.3<br>(258 / 48.0) | 225 / 41.5<br>(258 / 48.0) |
| | All (log-uniform) | 89.3 / 14.1<br>(88.8 / 14.2) | 74.7 / 11.1<br>(73.5 / 11.0) | 74.6 / 11.0<br>(73.4 / 11.1) | 74.6 / 11.0<br>(73.4 / 11.1) |
| `mathri_erfc_cr_x8` | [-π/2, π/2] | 133 / 13.3<br>(155 / 16.6) | 344 / 38.1<br>(395 / 44.5) | 344 / 38.1<br>(395 / 44.6) | 344 / 38.1<br>(395 / 44.6) |
| | All (log-uniform) | 138 / 15.0<br>(141 / 16.1) | 109 / 12.0<br>(114 / 12.8) | 109 / 12.0<br>(113 / 12.8) | 109 / 12.0<br>(113 / 12.8) |
| `mathri_erfc_p0` | [-π/2, π/2] | 41.7 / 8.0<br>(53.9 / 12.4) | 111 / 31.9<br>(112 / 32.2) | 112 / 31.9<br>(112 / 32.2) | 112 / 31.9<br>(113 / 32.1) |
| | All (log-uniform) | 30.4 / 7.4<br>(30.5 / 7.5) | 87.1 / 80.0<br>(40.0 / 29.4) | 87.0 / 80.0<br>(40.0 / 29.4) | 87.5 / 80.2<br>(40.1 / 29.3) |
| `mathri_erfc_p0_x2` | [-π/2, π/2] | 52.2 / 8.5<br>(60.1 / 11.2) | 155 / 40.4<br>(158 / 41.4) | 155 / 40.4<br>(158 / 41.4) | 155 / 40.3<br>(158 / 41.3) |
| | All (log-uniform) | 36.5 / 7.4<br>(36.8 / 7.5) | 147 / 69.3<br>(68.7 / 27.5) | 146 / 69.3<br>(68.6 / 27.6) | 146 / 69.4<br>(68.6 / 27.6) |
| `mathri_erfc_p0_x4` | [-π/2, π/2] | 89.2 / 9.3<br>(94.3 / 11.3) | 258 / 46.3<br>(261 / 47.0) | 258 / 46.2<br>(261 / 47.0) | 258 / 46.1<br>(261 / 46.9) |
| | All (log-uniform) | 59.2 / 5.8<br>(59.9 / 6.1) | 249 / 56.4<br>(119 / 20.2) | 248 / 56.5<br>(119 / 20.2) | 247 / 56.3<br>(119 / 20.2) |
| `mathri_erfc_p0_x8` | [-π/2, π/2] | 102 / 9.2<br>(117 / 10.3) | 406 / 44.8<br>(416 / 45.6) | 406 / 44.8<br>(417 / 45.7) | 406 / 44.9<br>(418 / 45.7) |
| | All (log-uniform) | 84.3 / 6.3<br>(86.0 / 6.7) | 323 / 37.3<br>(148 / 14.9) | 322 / 37.5<br>(148 / 14.9) | 322 / 37.4<br>(148 / 14.8) |
| `mathri_erfc_p5` | [-π/2, π/2] | 34.4 / 6.5<br>(39.3 / 7.0) | 86.4 / 28.4<br>(93.6 / 29.6) | 86.4 / 28.5<br>(93.5 / 29.6) | 86.4 / 28.4<br>(93.6 / 29.7) |
| | All (log-uniform) | 30.1 / 7.4<br>(30.2 / 7.5) | 89.6 / 80.8<br>(40.0 / 29.5) | 89.6 / 80.8<br>(39.9 / 29.5) | 89.6 / 80.8<br>(40.0 / 29.5) |
| `mathri_erfc_p5_x2` | [-π/2, π/2] | 43.8 / 6.1<br>(46.1 / 6.5) | 132 / 34.8<br>(138 / 36.7) | 132 / 34.8<br>(138 / 36.7) | 132 / 34.9<br>(138 / 36.7) |
| | All (log-uniform) | 42.0 / 7.6<br>(42.1 / 7.5) | 151 / 71.7<br>(68.5 / 27.6) | 151 / 71.7<br>(68.3 / 27.6) | 151 / 71.5<br>(68.4 / 27.6) |
| `mathri_erfc_p5_x4` | [-π/2, π/2] | 73.2 / 6.9<br>(76.7 / 6.8) | 217 / 38.9<br>(230 / 42.1) | 217 / 38.8<br>(230 / 42.2) | 217 / 38.9<br>(230 / 42.2) |
| | All (log-uniform) | 58.5 / 5.9<br>(59.4 / 5.9) | 252 / 57.4<br>(118 / 19.9) | 253 / 57.5<br>(118 / 19.9) | 252 / 57.3<br>(118 / 19.9) |
| `mathri_erfc_p5_x8` | [-π/2, π/2] | 81.7 / 7.5<br>(86.5 / 7.5) | 347 / 38.9<br>(381 / 41.1) | 346 / 38.9<br>(381 / 41.1) | 347 / 38.9<br>(381 / 41.0) |
| | All (log-uniform) | 83.7 / 6.0<br>(84.3 / 6.0) | 320 / 37.3<br>(148 / 14.2) | 319 / 37.1<br>(148 / 14.2) | 319 / 37.1<br>(148 / 14.2) |
| `mathri_erfc_in` | [-π/2, π/2] | 52.2 / 17.6<br>(64.2 / 22.1) | 142 / 142<br>(111 / 36.3) | 142 / 142<br>(111 / 36.3) | 142 / 142<br>(111 / 36.2) |
| | All (log-uniform) | 29.4 / 23.9<br>(29.5 / 24.0) | 117 / 118<br>(31.3 / 21.5) | 117 / 118<br>(31.3 / 21.6) | 118 / 118<br>(31.3 / 21.6) |
| `mathri_erfc_in_x2` | [-π/2, π/2] | 70.8 / 19.3<br>(80.0 / 22.8) | 172 / 86.7<br>(132 / 38.6) | 172 / 86.7<br>(132 / 38.6) | 172 / 86.7<br>(132 / 38.6) |
| | All (log-uniform) | 50.6 / 21.2<br>(52.0 / 22.3) | 137 / 67.3<br>(52.8 / 24.2) | 137 / 67.2<br>(52.7 / 24.1) | 137 / 67.3<br>(53.0 / 24.1) |
| `mathri_erfc_in_x4` | [-π/2, π/2] | 127 / 21.5<br>(135 / 23.6) | 223 / 55.1<br>(194 / 34.9) | 223 / 55.2<br>(194 / 34.9) | 222 / 55.4<br>(194 / 34.9) |
| | All (log-uniform) | 73.6 / 12.7<br>(75.3 / 13.0) | 155 / 37.4<br>(76.0 / 13.0) | 155 / 37.7<br>(76.4 / 13.1) | 154 / 37.8<br>(76.2 / 13.1) |
| `mathri_erfc_in_x8` | [-π/2, π/2] | 186 / 20.4<br>(207 / 24.0) | 297 / 37.8<br>(282 / 32.8) | 297 / 38.0<br>(282 / 32.9) | 297 / 37.9<br>(282 / 32.8) |
| | All (log-uniform) | 104 / 10.1<br>(107 / 10.7) | 190 / 24.3<br>(106 / 11.8) | 190 / 24.3<br>(106 / 11.8) | 190 / 24.2<br>(106 / 11.8) |

The `mathri_erfc_cr` rows come from a later run than the others (`erfc` and `mathri_erfc_p0` measured within 1% of the cells above in that run). It runs the fast paths (`p0`'s kernels, with degree-12 cells above `7/16`), then Ziv's test, and calls the accurate path where the test fails.

## Programs

`mathri_erfc_p0` (`Mathri/Erfc/F64/Fn.lean`, `Mathri.Erfc.c64IR`) reads `a = |x|` off the word of `x`:

    a < 2^-30:                    p = c1h·x,  H = 1 - p,  L = (1 - H) - p
    2^-30 ≤ a, x < 7/16,
      x > -95/16:                 s + l = erf x (erf's kernel),  H = 1 - s,  L = ((1 - H) - s) - l
    7/16 ≤ x < 27.25:             erfc x = 2^-K · 2^(-j/256) · e^ζ · erfcx x
    27.25 ≤ x:  +0                x ≤ -95/16:  2

The path from `7/16` works as follows:

    xh = x with 26 bits,  xl = x - xh,  Xh = xh·xh (exact),  Xl = (xh + xh)·xl + xl·xl
    sh = Xh·(1/(2 log 2)) + 1.5·2^43,  kf = sh - 1.5·2^43,  n = low 51 bits of sh's word
    z = ((kf·L1 - Xh) + kf·L2) - Xl              z ≈ ζ = n·log 2/256 - x²,  |z| < 0.003
    w = z + z²·(1/2 + z·(1/6 + z·(1/24 + z/120)))   w ≈ e^z - 1
    j = n mod 256,  K = n >> 8,  th + tl = 2^(-j/256)   (table, th of 26 bits)
    u = th·w + tl·(1 + w)                         th + u ≈ 2^(-j/256)·e^z
    Ph + Pl = erfcx x                             96 cells: 16 per binade from 7/16, degree 9
    A = th·hi(Ph),  B = th·(Ph - hi(Ph))          (exact)
    S = A + B,  L = ((A - S) + B) + (th·Pl + u·(Ph + Pl))
    r = S + L (round-to-nearest) or fixDD(S, L) (the directed modes)
    result = (r·2^(600-K))·2^-600

`Ph + Pl` is a double-double, from the shared head `Mathri.F64.hddM`, as in `erf`. Its cell is `(word(a) >> 48) - 0x3fdc`, centered at `c`, with `z = a - c` exact. Every operation rounds in the caller's mode; the program uses no FMA, and serves both ladders.

In the directed modes `MATHRI_RM_ALT64` runs `mathri_erfc_p0_any` (`fixDD` last): with FMA below `|x| = 26`, and `mathri_erfc_p0` in round-to-nearest from there on; without FMA on every finite input, faithful within an ulp with no axiom ([`Tail.lean`](../Mathri/Erfc/F64/AnyMode/NoFma/Tail.lean)). Beyond `26` the result can be subnormal (from about `26.55`). In round-to-nearest, the final `·2^-600` then rounds a second time, but the result stays faithful. In a directed mode it would not.

## Proof

**Small paths** (`Mathri/Erfc/F64/Small.lean`):

- `1 - s` is computed as `H + t` within `2^-100`, in any mode (`one_sub_spec`). `H ≥ 1/2` by monotonicity, since `1/2` is a grid point, so `1 - H` is exact.
- `t - l` rounds with error `2^-52·(2^-49 + |l|)`. `Mathri.Erf.e64Ker_specL` adds `|l| ≤ 2^-11` to erf's kernel bound. That bound is checked on erf's 94 cells (`e.L`) and on its small path.
- Erf's error, `(2^-54 - 2^-60)·|erf x|`, fits within the same relative bound on `erfc x = 1 - erf x`, with `0.07·(2^-54 - 2^-60)` to spare. The reason is that `erf x ≤ erf(7/16) < 0.4648`, which is decided by a FloatLib enclosure.
- Below `2^-30`, `c1h·x` is within `2^-80` of `erf x` (`Mathri.Erf.erf_lin`).

**Big path** (`Mathri/Erfc/F64/{Sq,Red,ExpPoly,Table,Comb,XCell,Cell,Big,Fin}.lean`):

- `Sq`: `|Xh + Xl - x²| ≤ x²/2^72`, with `Xh` a multiple of `2^-54`.
- `Red`: `|z - ζ| ≤ 2^-59`. This reuses `Mathri.Exp2.grid_red` (`n` exact in the word of `sh`, `kf = n/512`) and `Mathri.Exp.lg_bounds`.
- `ExpPoly`: `|w - (e^z - 1)| ≤ 9·2^-62` and `|u - (th·w + tl·(1 + w))| ≤ 2^-59`.
- `Table`: `|th + tl - 2^(-j/256)| ≤ 2^(-j/256)·2^-76`, by 256th powers in the kernel.
- `XCell` and `Cell`: `|Ph + Pl - erfcx x| ≤ 2^-57·erfcx x`, `|Pl| ≤ Ph/512` and `2^-8 ≤ Ph ≤ 1`.
  - Each cell is split into `S` pieces. Each piece is checked with `erfcxCellErr` (`Mathri/Real/Erfcx.lean`): a Taylor model of `erfcx` from its ODE, and FloatLib's enclosure of `erfcx` at the piece's center.
  - There are 458 pieces in total, in `Mathri/Erfc/F64/Cert/Cells<k>.lean`, one theorem per piece.
  - The worst cells, 52 and 68, are at `2^-57.6`.
- `Comb`: `|S + L - (th·Ph + th·Pl + u·(Ph + Pl))| ≤ 6·Ph·2^-60`.
- `Big`: in total, `|S + L - V| ≤ 31·2^-60·V` with `V = 2^K·erfc x`. The terms are `8.1` (table, reduction, `e^z`), `8.5` (cells) and `12.1` (combination).
- `Fin`, the scaling:
  - It is exact when `r·2^-K` is normal. That always holds in the directed modes, where `x < 26` gives `K ≤ 975`.
  - In round-to-nearest, below `2^-1022` the sum `S + L` is below `2^(K-1022)`. So after the scaling its first rounding errs by at most `2^-1076`, and with the `31·2^-60` relative error the total stays under `2^-1075`. The second rounding then keeps the result within an ulp (`c64BigFin_rn`).

**Ends** (`Mathri/Erfc/F64/Range.lean`): from `27.25`, `erfc x ≤ e^(-x²)/(x√π) ≤ e^(-x²)/32 < 2^-1074`, so `+0` is within an ulp. Up to `-95/16`, `erfc x > 2 - 2^-54`, so the result is `2`. Infinities and NaN follow C, and `±0` gives exactly `1` in every mode.

`Mathri/Erfc/F64/P0/Spec.lean` puts it together:

- `c64_rn_spec`: every finite input in round-to-nearest.
- `erfc_alt64_spec`: `ErfcSpec64 … 0` for `runAlt64` with the bound `26`, in every mode of C.

The data (cells, the `2^(-j/256)` table and the piece parameters) come from [`tools/gen_erfc64.py`](../tools/gen_erfc64.py).

## `mathri_erfc_p5`

Within `2^5` ulp of `erfc x` (`Mathri.Erfc.F64.P5.Gen`, `Mathri.Erfc.F64.P5.GenFma`, `Mathri/Erfc/F64/P5/Fn.lean`, `Mathri.Erfc.c64QFn`): `erfc_p0` with its small path (`2^-30 ≤ a`, `x < 7/16`, `x > -95/16`) replaced: the pair `(s, l)` of `erf_p4` (`2^-49` relative, `Mathri.Erf.PairQ`), and `(1 - s) - l` in two roundings of the mode, instead of `erf_p0`'s double-double and the compensated `1 - s`. The tiny path and the path from `7/16` are `erfc_p0`'s (the program of the directed modes, `mathri_erfc_p5_any`, again below `|x| = 26`). The two roundings add less than `4·2^-52` relatively to the pair's `2^-49`: below `2^-48`, hence `2^5` ulp (`Mathri/Erfc/F64/P5/Spec.lean`, `c64QSmall_spec`).

## `mathri_erfc_cr`

`mathri_erfc_cr` (`Mathri/Erfc/F64/CR/Fn.lean`, `Mathri.Erfc.ecfcIR`) is correctly rounded in every rounding mode, on the axioms `Mathri.TMD.erfc_tmd` (`Mathri/Erfc/F64/CR/TMD.lean`) and `Mathri.TMD.erf_tmd` (that of `erf_cr`). It runs in the caller's mode and is printed without the rounding-mode guard (`crModes64`; the FMA variant below as well). This program uses no FMA. On `a = |x|`:

    |x| < 2^-55:            1 - x (erfc x and 1 - x lie in the same cell of the 54-bit grid)
    2^-55 ≤ a < 2^-30:      p_0's pair H + L = 1 - c1h·x; Ziv's test with e = a·Kt
    2^-30 ≤ a, x < 7/16,
      x > -95/16:           p_0's pair H + L = 1 - (s + l) from erf's kernel; Ziv's test with
                            e = zEc[i] on erf's cells, a·Kc below 1/16
    7/16 ≤ x < 26.5:        2^-K·(H + Lo) (`cfBigM`, below); Ziv's test with e = H·zE[i], the result
                            scaled by 2^-K
    26.5 ≤ x < 27.25:       the accurate path (subnormal results)
    27.25 ≤ x:              2^-1074·0.25 rounded in the caller's mode (+0 or 2^-1074, with underflow)
    x ≤ -95/16:             2 - 2^-60 rounded in the caller's mode
    +∞ → +0, -∞ → 2, NaN → NaN

Ziv's test computes `lb = H + (L - e)` and `ub = H + (L + e)` in the caller's mode and returns `lb` when they agree, else calls the accurate path. Above `7/16` the fast path is that of `p0` with degree-12 cells and a longer product:

    Ph + Pl = erfcx x, cell (ax >> 48) - 0x3fdc of degree 12, renormalized
    t1 = kf·L1 - Xh (exact),  a = kf·L2 - Xl,  wl = a + q(t1 + a)     1 + t1 + wl ≈ e^ζ
    S + L = (th + tl)·(Ph + Pl),  H + Lo = (S + L)·(1 + t1 + wl)      (exact splits, no FMA)

The accurate path is the cold C function `erfc_accurate` (`Mathri/Erfc/F64/CR/AccFn.lean`, `eacBody`), straight-line 64-bit integer code:

- `7/16 ≤ x < 27.25` (`Mathri.Erfc.ecuN`, the word program `gEcu`): `x²` exactly in 128 bits, `Y ≈ (2048 - x²/log 2)·2^128` with the `I` of `exp`'s accurate path, `exp2`'s accurate kernel gives `V ≈ e^(-x²)·2^(2176-J)`, a cell polynomial of degree 24 in 128-bit fixed point gives `Q ≈ erfcx(x)·2^S` (96 cells, 16 a binade, coefficients from two tables of 32-bit limbs, the four leading ones of each cell apart: 40 KB where one table of `2^14` words had 64 KB), and `T = Q·V` gives the cell `n` of `erfc x` on the 54-bit grid (`Mathri.F64.g54`), subnormal results included;
- below `7/16` (and `x > -95/16`): `erf_cr`'s word programs give the cell of `erf |x|`, and the cell of `1 ∓ erf |x|` follows from it with a shift (`Mathri.Erfc.ecLow`): every point of the grid in `[1/2, 2)` is `1 ±` a point of the grid below `1`.

Either gives `2^64 - 1` when the value is too close to a point of the grid to decide, which reaches a `fail` node. Otherwise the output word is `n/2`, moved up or not by the caller's mode, read from the probes `1 ± 2^-60` (`Mathri.Erf.eaOutW`), with underflow raised when the cell lies below `2^-1022`. The probes take the sign word `n & 2^63`, which is `0` on every cell: a literal `0` would make them constants, which the C compiler folds in round-to-nearest, and the directed modes would then get the round-to-nearest result.

### Proof

`Mathri/Erfc/F64/CR/Spec.lean`: `ecfc_round` (in every mode, on a finite `x`, `erfc x` rounded in the mode), `ecfc_isRound` (for `crModes64`), `ecfc_spec` (round-to-nearest, `ErfcSpec64CR`) and `ecfc_noFail` (no run fails):

- the accurate path (`Mathri/Erfc/F64/CR/{Acc,AccExp,AccCell,AccSpec,AccUp,AccLow,AccRound}.lean`): above `7/16`, `|T - y| ≤ 2^134.2` for the exact `y`, so by `erfc_tmd` the word program decides the cell (`ecuW_ne`, `ecuW_spec`); below, `erf_tmd` gives the cell `n` of `erf |x|` (`Mathri.Erf.ea_cell`), in `(2^-56, 1/2)` for `x > 0` (`erf(7/16) < 0.4648`) and `(2^-56, 1)` for `x < 0`, so the shift is exact (`ecLowW_ow`); `eaOut_round0` rounds any cell, zero and subnormal results included (`eac_round`);
- Ziv's tests: `ct_round`, `cs_round` (`Mathri/Erfc/F64/CR/SmallZiv.lean`: erf_cr's bounds plus the rounding of `l` once more) and `cfFast_spec` (`FastRed`, `FastComb`, `FastBig`, `FastOut`: `H + Lo` within `(ET_i/lo_i + 2^-62)·V` of `V = 2^K·erfc x`); the certificates `FastCert` check the degree-12 cells, the table of `2^(-j/256)` and `zE`;
- `|x| < 2^-55`: `1 - x` and `erfc x` lie in `(1 - 2^-54, 1)` or `(1, 1 + 2^-53)` (`tiny0_round`); from `27.25`, `0 < erfc x < 2^-1075` (`erfc_lt1075`, by `erfcx`) and so does `2^-1076` (`zero_round`); up to `-95/16`, `2 - 2^-53 < erfc x < 2` (`two_round`);
- `ecfc_noFail`: a run fails only where the accurate path returns `2^64 - 1` (`ecfcG_fails`, `eacBody_fails`), which the axioms exclude (`eac_ne`).

The axiom `erfc_tmd`: for finite `x` with `2^-55 ≤ |x|` and `-6 ≤ x ≤ 27.5`, no point of the grid lies within `2^-116·erfc x` of `erfc x`. It rests on CORE-MATH's list of hard cases (`erfc.wc`, BaCSeL, 43 bits); `tools/tmd_erfc64.c` recomputes them with MPFR: the closest are `0x1.32cf39dceda5ap-16`, at `2^-112.93·erfc x` from a midpoint, and `0x1.0ca37ce17afa6p+1`, at `2^-111.10·erfc x` from a binary64.

Data and certificates come from [`tools/gen_erfc64cr.py`](../tools/gen_erfc64cr.py) (`FastData.lean`, `FastCert/Cells<k>.lean`, `SmallData.lean`) and [`tools/gen_erfc64acc.py`](../tools/gen_erfc64acc.py) (`AccData.lean`, `AccCert/Cells<k>.lean`).

## With FMA

With FMA, `mathri_erfc_cr` runs a variant (`Mathri.Erfc.F64.CR.GenFma`, `Mathri/Erfc/F64/CR/Fma/`) with the same promise, the same certificates and the same axioms. Each exact product is `p = a·b` with its error `fma(a, b, -p)` instead of splits: `x² = Xh + Xl` with `Xl = fma(x, x, -Xh)` (`Red`), the combination `S = th·Q1`, `E = fma(th, Q1, -S)` (`Comb`), and the final product (`Mul`); `t1`, `a` and `wl` take one `fma` each, and the cells' head and Horner steps are those of `erf`'s FMA kernel (`Mathri.Erf.hddF`, `Mathri.Exp10m1.hornerFM`), which the small path also runs. The accurate path is that of the FMA-free program. On the M4 the scalar latency drops from 122 to 96 cycles.

## The first stage of `_cr`

`mathri_erfc_cr` in round-to-nearest first tries the rows of `erf` ([erf.md](erf.md#the-first-stage-of-_cr)) as `1 ∓ erf |x|`, for `|x| ≥ 2^-60` and `-95.5/16 < x < 32.5/16` (`Mathri.Erfc.F64.CR.Row.Gen` with FMA, `Row.NoFma` without; written by [`tools/gen_erfc_row.py`](../tools/gen_erfc_row.py)). The reduced argument takes the sign of `-x`, a row holds `1 ∓ erf (j/16)` and the constant of the rounding test for either sign of `x`, and the sign picks them without a branch. The inputs that the test rejects run the program above as a cold function (`erfc_cr_slow`), every other input as `erfc_cr_dir` (with FMA, the work version `mathri_erfc_cr_all`).

The certified constants reject 3.8% of the inputs on average over the cells of `x > 0`, more towards `2` as `erfc` gets small beside the error, and 0.05% below `0`. As for `erf`, what the test accepts is proved rounded without an axiom (`Mathri.Erfc.erfcRow_acc`); the checks of the polynomials are those of `erf`.

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erfc` | 83.4 / 37.9 | 87.2 / 33.2 | 41.4 / 17.4 |

The SPMD versions run the same program. A lane that the test rejects runs the program for every input by itself (`erfc_cr_slow`, scalar); for a lane outside the range of the rows, and outside round-to-nearest, they run that program on all lanes at once (`erfc_cr_dir`, `Mathri.Erf.dirCall`). On the same cloud machine, latency of a call / throughput per element, the minimum of six runs, three in each of two link orders; most cells had runs more than 15% above the minimum. Round-to-nearest (RN) and round-up (RU):

| Lanes | RN, `cr_all` | RN, `cr` | RU, `cr_all` | RU, `cr` |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 119.0 / 35.6 | 59.4 / 21.7 | 126.3 / 47.6 | 118.8 / 36.1 |
| 4 | 163.2 / 28.1 | 79.4 / 14.6 | 173.0 / 38.2 | 163.1 / 28.5 |
| 8 | 223.5 / 22.2 | 117.7 / 11.3 | 237.3 / 23.4 | 224.3 / 22.9 |

The printed C agrees with MPFR and CORE-MATH in round-to-nearest on `tests/random_cm64.c`'s inputs, 10<sup>8</sup> of each of its seven classes.

## `_p0`, `_p5` and `_in`

As for `erf` ([erf.md](erf.md#_p0-_p4-and-_in)), in round-to-nearest, with FMA (the modules `Row.Gen`) and without (`Row.NoFma`), and with no axiom but in the program that `_in` keeps. Outside the tables, `_p0` and `_p5` share (`Mathri/Erfc/F64/Row/Tail.lean`):

    27.25 ≤ x:       +0
    x ≤ -95/16:      2
    |x| < 2^-30:     1 - x·RN(2/√π), and NaN for NaN
    the rest:        the big path of the program above, as the function `erfc_big`

The SPMD versions choose among the first three without a branch and run the big path only for a lane that needs it. As in `erf`, the product takes `0` for `x` from `2^-30` on.

* **`mathri_erfc_p0`** (`Mathri.Erfc.F64.P0.Row.Gen`): the first stage of `_cr` without its rounding test, for `|x| ≥ 2^-30` and `-95.5/16 < x < 32.5/16`.
* **`mathri_erfc_in`** (`Mathri.Erfc.F64.IN.Row.Gen`): the same kernel value and range with the neighbour test, its `w` from the constant of the row's rounding test for the sign of `x`, from `|x| = 2^-60` on. Where the ends are those next to `0`, `1` or `2` they are constants (`Mathri.Erfc.erfcInTail`); the other inputs, and those that fail the test, take the program below, `mathri_erfc_in_full`.
* **`mathri_erfc_p5`** (`Mathri.Erfc.F64.P5.Row.Gen`): the table of `mathri_erfcf_cr` ([erfcf.md](erfcf.md#the-cells-of-_cr)) on the binary64 argument, within `2^-49·erfc x` for `|x| ≥ 2^-30` and `-125/32 < x < 191/64`: the certificates of its cells hold for every real argument. For `-95/16 < x ≤ -125/32` the result is `2 - erfc |x|`, by the big path.

Outside round-to-nearest `_p0` and `_p5` run `mathri_erfc_p0_any` and `mathri_erfc_p5_any`, below `|x| = 26` with FMA and on every finite input without.

## `mathri_erfc_in`

`mathri_erfc_in` (`Mathri/Erfc/F64/IN/Fn.lean`) gives a strict enclosure of `erfc x`, on the axioms of `erfc_cr` (`erfc_tmd`, and `erf_tmd` for the cells it shares with `erf`), which are on the 54-bit grid and so need no strict counterpart. The tiny, small and big paths share their programs with `erfc_cr` up to the pair `(H, L)` and the bound of Ziv's test (`Mathri.Erfc.csPre`, `cfPre`, `cfPreF`); in place of the test they take `sin_in`'s step (`Mathri.Sin.zStep`) with twice that bound, which gives the truncation of `H + L` and the side of `erfc x`, or sends the input to the accurate path; the big path scales the ends by `2^-K` as `erfc_cr` does. The cold function returns the cell of the 54-bit grid holding `erfc x`, and the ends are its words (`Mathri.F64.cellInW`). `|x| < 2^-55` gives the cell next to `1` on the side of `-x`; from `27.25`, `[+0, 2^-1074]`; up to `-95/16`, `[2 - 2^-52, 2]`; `±0` give `[1, 1]`, `+∞` `[+0, +0]`, `-∞` `[2, 2]`, NaN `[NaN, NaN]`.

This program is the slow path of the one [above](#_p0-_p5-and-_in): `Mathri.Erfc.F64.IN.GenFma`, on the kernels of `erfc_cr` with FMA, and `Mathri.Erfc.F64.IN.Gen` without. The proofs hold in round-to-nearest: with FMA the C keeps the rounding-mode guard. Without FMA, outside round-to-nearest, `_in` first runs a program of the caller's mode ([`Mathri/Erfc/F64/AnyMode/NoFma/`](../Mathri/Erfc/F64/AnyMode/NoFma/)): the FMA-free rows of `erfc_cr` for `-95/16 < x < 65/32` as `h + l` with a two-ended test, and the ends next to 0, 1 or 2 outside; where it cannot decide, the guarded program runs.
