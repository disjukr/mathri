# `mathri_exp10m1_*`: binary64 `10^x - 1`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `exp10m1` | [-π/2, π/2] | 76.8 / 30.1 | 76.8 / 30.2 | 76.8 / 30.2 | 76.7 / 30.2 |
| | All (log-uniform) | 37.9 / 20.6 | 37.7 / 20.5 | 37.7 / 20.5 | 37.8 / 20.6 |
| Metallic `exp10m1` | [-π/2, π/2] | 76.2 / 24.5 | 76.2 / 24.5 | 76.2 / 24.5 | 76.2 / 24.5 |
| | All (log-uniform) | 187 / 90.4 | 187 / 90.5 | 187 / 90.6 | 187 / 90.6 |
| pxfm `f_exp10m1` | [-π/2, π/2] | 53.7 / 10.8 | 53.7 / 10.8 | 53.7 / 10.8 | 53.7 / 10.8 |
| | All (log-uniform) | 37.5 / 22.9 | 37.5 / 23.0 | 37.5 / 23.1 | 37.5 / 23.1 |
| `mathri_exp10m1_cr` | [-π/2, π/2] | 46.7 / 10.9<br>(53.1 / 13.2) | 49.4 / 15.1<br>(67.6 / 19.8) | 49.4 / 16.0<br>(67.7 / 19.8) | 49.4 / 16.0<br>(67.6 / 19.8) |
| | All (log-uniform) | 42.5 / 19.7<br>(104 / 81.8) | 236 / 234<br>(44.8 / 21.1) | 236 / 234<br>(44.9 / 21.1) | 242 / 238<br>(45.0 / 21.1) |
| `mathri_exp10m1_cr_x2` | [-π/2, π/2] | 56.7 / 10.3<br>(59.7 / 11.5) | 70.7 / 14.7<br>(88.9 / 20.1) | 70.7 / 14.6<br>(89.0 / 20.1) | 70.8 / 14.7<br>(89.1 / 20.1) |
| | All (log-uniform) | 68.3 / 23.9<br>(223 / 90.9) | 380 / 191<br>(70.8 / 22.7) | 382 / 191<br>(70.9 / 22.8) | 384 / 190<br>(70.8 / 22.8) |
| `mathri_exp10m1_cr_x4` | [-π/2, π/2] | 87.5 / 10.9<br>(92.7 / 12.6) | 111 / 15.8<br>(134 / 21.4) | 111 / 15.8<br>(134 / 21.4) | 111 / 15.8<br>(134 / 21.4) |
| | All (log-uniform) | 126 / 22.7<br>(396 / 86.2) | 616 / 150<br>(110 / 17.2) | 617 / 150<br>(110 / 17.2) | 622 / 149<br>(110 / 17.2) |
| `mathri_exp10m1_cr_x8` | [-π/2, π/2] | 113 / 10.8<br>(120 / 12.1) | 157 / 15.6<br>(187 / 20.1) | 157 / 15.6<br>(187 / 20.2) | 157 / 15.6<br>(187 / 20.2) |
| | All (log-uniform) | 215 / 23.5<br>(711 / 86.1) | 1004 / 124<br>(135 / 14.1) | 1007 / 124<br>(135 / 14.1) | 1018 / 125<br>(136 / 14.1) |
| `mathri_exp10m1_p0` | [-π/2, π/2] | 41.7 / 6.4<br>(49.1 / 8.1) | 51.3 / 10.4<br>(69.9 / 14.4) | 51.4 / 10.4<br>(69.8 / 14.4) | 51.3 / 10.4<br>(69.9 / 14.4) |
| | All (log-uniform) | 44.4 / 18.9<br>(44.2 / 19.1) | 83.8 / 73.0<br>(48.7 / 25.6) | 83.7 / 73.0<br>(48.8 / 25.6) | 83.8 / 72.9<br>(48.7 / 25.6) |
| `mathri_exp10m1_p0_x2` | [-π/2, π/2] | 49.0 / 5.8<br>(53.1 / 7.0) | 64.8 / 9.1<br>(78.5 / 12.8) | 64.8 / 9.1<br>(78.5 / 12.8) | 64.9 / 9.1<br>(78.5 / 12.8) |
| | All (log-uniform) | 61.0 / 14.8<br>(60.8 / 14.9) | 166 / 75.9<br>(58.2 / 20.2) | 165 / 75.8<br>(58.5 / 20.2) | 166 / 76.0<br>(58.5 / 20.3) |
| `mathri_exp10m1_p0_x4` | [-π/2, π/2] | 72.8 / 6.5<br>(79.3 / 7.6) | 101 / 10.5<br>(117 / 14.4) | 101 / 10.5<br>(117 / 14.5) | 101 / 10.5<br>(117 / 14.4) |
| | All (log-uniform) | 89.3 / 12.2<br>(89.4 / 12.3) | 270 / 62.2<br>(97.5 / 14.1) | 270 / 62.5<br>(97.4 / 14.3) | 270 / 62.4<br>(97.6 / 14.2) |
| `mathri_exp10m1_p0_x8` | [-π/2, π/2] | 83.8 / 6.5<br>(94.9 / 7.6) | 127 / 10.4<br>(151 / 14.3) | 127 / 10.4<br>(151 / 14.4) | 127 / 10.5<br>(151 / 14.4) |
| | All (log-uniform) | 118 / 11.4<br>(119 / 11.5) | 377 / 44.4<br>(135 / 13.7) | 376 / 44.3<br>(135 / 13.7) | 377 / 44.2<br>(135 / 13.7) |
| `mathri_exp10m1_p8` | [-π/2, π/2] | 35.3 / 7.2<br>(42.0 / 6.2) | 51.3 / 10.5<br>(69.9 / 14.4) | 51.3 / 10.4<br>(69.8 / 14.4) | 51.4 / 10.4<br>(69.9 / 14.4) |
| | All (log-uniform) | 45.5 / 25.6<br>(44.8 / 23.9) | 83.9 / 73.4<br>(48.8 / 24.9) | 83.9 / 73.3<br>(48.7 / 25.0) | 84.0 / 73.3<br>(48.7 / 25.0) |
| `mathri_exp10m1_p8_x2` | [-π/2, π/2] | 39.2 / 4.6<br>(45.9 / 5.5) | 64.7 / 9.0<br>(78.4 / 12.8) | 64.7 / 9.0<br>(78.5 / 12.8) | 64.7 / 9.1<br>(78.5 / 12.8) |
| | All (log-uniform) | 61.2 / 16.3<br>(58.1 / 14.4) | 170 / 78.9<br>(58.2 / 20.1) | 170 / 79.0<br>(58.3 / 20.1) | 169 / 79.0<br>(58.4 / 20.2) |
| `mathri_exp10m1_p8_x4` | [-π/2, π/2] | 64.6 / 5.0<br>(71.4 / 5.9) | 101 / 10.5<br>(117 / 14.5) | 101 / 10.5<br>(117 / 14.5) | 101 / 10.5<br>(117 / 14.5) |
| | All (log-uniform) | 88.3 / 12.8<br>(84.6 / 10.7) | 284 / 65.6<br>(97.7 / 14.2) | 284 / 65.6<br>(97.6 / 14.3) | 284 / 65.6<br>(97.4 / 14.2) |
| `mathri_exp10m1_p8_x8` | [-π/2, π/2] | 82.1 / 5.4<br>(91.8 / 6.5) | 131 / 10.6<br>(158 / 14.7) | 131 / 10.7<br>(158 / 14.8) | 131 / 10.7<br>(157 / 14.9) |
| | All (log-uniform) | 130 / 13.3<br>(118 / 11.1) | 409 / 47.7<br>(143 / 14.3) | 408 / 47.5<br>(143 / 14.2) | 408 / 47.6<br>(143 / 14.3) |
| `mathri_exp10m1_p9` | [-π/2, π/2] | 31.0 / 5.0<br>(44.5 / 5.6) | 51.3 / 9.9<br>(69.9 / 13.7) | 51.4 / 9.9<br>(69.8 / 13.7) | 51.3 / 9.9<br>(69.9 / 13.7) |
| | All (log-uniform) | 44.3 / 20.2<br>(44.7 / 20.4) | 84.0 / 73.0<br>(48.7 / 25.7) | 83.9 / 72.9<br>(48.7 / 25.7) | 83.9 / 73.0<br>(48.7 / 25.7) |
| `mathri_exp10m1_p9_x2` | [-π/2, π/2] | 36.7 / 3.3<br>(45.3 / 4.3) | 64.8 / 9.1<br>(78.5 / 12.8) | 64.8 / 9.1<br>(78.4 / 12.8) | 64.7 / 9.1<br>(78.5 / 12.8) |
| | All (log-uniform) | 67.5 / 17.4<br>(67.7 / 17.6) | 169 / 78.5<br>(58.5 / 20.1) | 169 / 78.5<br>(58.4 / 20.2) | 169 / 78.5<br>(58.5 / 20.2) |
| `mathri_exp10m1_p9_x4` | [-π/2, π/2] | 57.9 / 4.2<br>(68.9 / 5.1) | 101 / 10.5<br>(117 / 14.5) | 101 / 10.5<br>(117 / 14.5) | 101 / 10.5<br>(117 / 14.5) |
| | All (log-uniform) | 108 / 14.9<br>(106 / 14.8) | 286 / 66.6<br>(97.7 / 14.3) | 285 / 66.4<br>(97.7 / 14.3) | 286 / 66.4<br>(97.8 / 14.2) |
| `mathri_exp10m1_p9_x8` | [-π/2, π/2] | 60.7 / 4.3<br>(76.1 / 4.9) | 129 / 10.6<br>(152 / 14.4) | 129 / 10.7<br>(152 / 14.4) | 129 / 10.7<br>(151 / 14.4) |
| | All (log-uniform) | 148 / 14.8<br>(148 / 14.6) | 409 / 48.5<br>(135 / 13.7) | 409 / 48.4<br>(135 / 13.6) | 410 / 48.5<br>(135 / 13.7) |
| `mathri_exp10m1_in` | [-π/2, π/2] | 53.3 / 12.7<br>(54.7 / 14.6) | 145 / 144<br>(87.1 / 22.8) | 145 / 144<br>(87.2 / 22.8) | 145 / 145<br>(87.2 / 22.8) |
| | All (log-uniform) | 117 / 85.7<br>(120 / 86.4) | 214 / 211<br>(51.8 / 27.7) | 213 / 211<br>(51.9 / 27.8) | 213 / 211<br>(52.0 / 27.7) |
| `mathri_exp10m1_in_x2` | [-π/2, π/2] | 58.6 / 12.3<br>(61.9 / 13.7) | 161 / 82.2<br>(102 / 23.1) | 161 / 82.1<br>(102 / 23.2) | 161 / 82.2<br>(102 / 23.2) |
| | All (log-uniform) | 233 / 91.7<br>(235 / 92.3) | 319 / 162<br>(68.6 / 25.1) | 318 / 162<br>(68.4 / 25.1) | 319 / 162<br>(68.5 / 25.2) |
| `mathri_exp10m1_in_x4` | [-π/2, π/2] | 91.4 / 13.0<br>(97.7 / 14.8) | 194 / 47.8<br>(134 / 21.6) | 194 / 47.8<br>(134 / 21.7) | 194 / 47.9<br>(134 / 21.7) |
| | All (log-uniform) | 391 / 87.1<br>(395 / 88.2) | 479 / 119<br>(99.8 / 18.6) | 479 / 119<br>(99.8 / 18.7) | 478 / 119<br>(99.8 / 18.6) |
| `mathri_exp10m1_in_x8` | [-π/2, π/2] | 123 / 13.2<br>(136 / 15.4) | 238 / 30.1<br>(191 / 21.5) | 238 / 30.1<br>(191 / 21.6) | 238 / 30.1<br>(192 / 21.6) |
| | All (log-uniform) | 705 / 86.5<br>(740 / 90.0) | 807 / 101<br>(160 / 18.8) | 807 / 101<br>(160 / 18.9) | 807 / 101<br>(160 / 18.8) |

On `|x| ≤ 0.003` (the polynomial path only), an earlier standalone harness gave `mathri_exp10m1_p0` 47.7 / 6.7 cycles, `_x8` 5.5 per element, with FMA or without.

## The fast paths

The tiny and the huge inputs of `_cr` with FMA take a rounding test on `c·x` or a constant result, chosen by selects, in front of the slow path ([optimizing.md](optimizing.md#inputs-of-every-magnitude), `Mathri/Exp10m1/F64/CR/Trivial.lean`, `QuickInst.lean`).

Each program begins with one short kernel in plain binary64 (`Mathri/Exp10m1/F64/Ker.lean`, `Quick.lean`), and ends as `expm1`'s: [expm1.md](expm1.md#the-fast-paths), with the ranges and the widths of the tests. With FMA the kernel is

    k, r                                   exp10's reduction by log10 2/512, |r| ≤ 2^-11.73
    t, lam                                 2^(k/512) = t·(1 + lam), t with 42 bits
    P = fma(r², fma(r, D4, D3), fma(r, D2, D1))
    q = fma(r, P, fma(lam, r·D1, lam))     t + t·q within 4.82·2^-63·t of 10^x (ker10_ok)

Without FMA the reduction is the FMA-free one of `exp10`'s `pN` tiers, and `y = r·RN(log 10)` goes to the polynomial of `e^y - 1` that the three functions share ([expm1.md](expm1.md#the-fast-paths); `NoFma/`): `t + t·q` within `4.13·2^-63·t` of `10^x` (`kerN10_ok`).

The sections below describe the slow paths, whole programs that run where a test fails and outside the range. The slow path of `cr` is the program of [Correct rounding](#correct-rounding).

`mathri_exp10m1_p9` (`P9/`) takes one step of the reduction and drops `lam` (`q = r·P`): within 2<sup>9</sup> ulp on `2^-54 ≤ |x| < 270` (`ker910_ok`), 226 ulp at most in 48 million inputs, with `mathri_exp10m1_p0` as its slow path. Without FMA it reduces in two steps, has the polynomial in `y` and runs on `2^-54 ≤ |x| < 192` (`ker9N10_ok`), 226 ulp at most in 16 million inputs. It serves `p9` and every weaker accuracy; [`p8`](#the-pn-tier) is a program of its own.

## Programs

`mathri_exp10m1_p0` (`Mathri/Exp10m1/F64/Fn.lean`) is faithful in round-to-nearest; the other modes run it in round-to-nearest behind the mode guard. Its paths:

    x = ±0                     y = x
    0 < |x| < 2^-8             the tiny path
    2^-8 ≤ |x|, -54 ≤ X < 60   exp2m1's main path on X = x·log2 10
    60 ≤ X < 1024              exp2m1's large path
    x ≥ 0x1.34413509f79ffp8    +∞, overflow                 (the least binary64 above 1024·log10 2)
    X < -54                    -1                           (from -0x1.041704c068efp4 down)
    NaN, +∞, -∞                NaN, +∞, -1

The main and large paths are those of the binary64 `exp2m1` ([exp2m1.md](exp2m1.md), `Mathri.Exp2m1.mainD`, `bigD`), around the kernel of the binary64 `exp10` ([exp10.md](exp10.md), `e10Ker64`, or `e10nKer64` without FMA), which gives `th + fl ≈ 2^(X - ie)` within `44·2^-69` relative. Their proofs take any real `X` with `2^X = 10^x`; only the word thresholds are new (`wP60`, the least binary64 with `x·log2 10 ≥ 60`; `wM54`, the least with `x·log2 10 > 54`, checked against the 128-bit enclosure of `log2 10`).

The tiny path keeps `x·log 10` exact in its leading part:

    s  = 2^200 if |x| < 2^-60, else 1
    xs = x·s                                  exact
    xh = xs with its 28 low bits cleared;  xl = xs - xh   exact
    S  = s0 + s1·x + … + s6·x^6               Horner, s0 = RN(log 10 - C1H)
    y  = (xh·C1H + (xl·C1H + xs·S))·s^-1      xh·C1H exact: C1H has 28 significant bits

`C1H` is `log 10` truncated to 26 fractional bits, `s1 … s6` the Chebyshev interpolant of `((10^z - 1)/z - log 10)/z` on `|z| ≤ 2^-8`, rounded to binary64 ([`tools/synth_exp10m1.py`](../tools/synth_exp10m1.py) `data`, `Mathri/Exp10m1/F64/Data.lean`). `x·(C1H + S(x))` is within `2^-59·|x|` of `10^x - 1` by `interval` (`Mathri.Exp10m1.F64.Cert`, `synth_exp10m1.py cert`), and `|10^x - 1| ≥ 2|x|`, so the sum before the last rounding is within `2^-55·|10^x - 1|` (`tiny_core64`, `Mathri/Exp10m1/F64/TinyErr.lean`). The scaling keeps every product of the path in the normal range, down to the subnormal inputs. When `s = 2^200`, the product by `2^-200` rounds once more, on the subnormal grid only when the result is subnormal; `scale_round` shows the two roundings stay within an ulp (`Mathri/Exp10m1/F64/Tiny.lean`). `RN(x·RN(log 10))` alone would not be faithful on the subnormal inputs.

`p0EFn_spec` (`Mathri/Exp10m1/F64/Spec.lean`) proves the program faithful around any kernel that meets `Mathri.Exp2.E64KerOK` on `x·log2 10` (`Mathri.Exp10.E10KerGood`); `Mathri.Exp10m1.F64.P0.Gen` applies it to `exp10`'s two kernels, each proved on its own: `certified` (FMA) and `noFma`.

## The pN tier

The public `p8`, with FMA and without; `p9` and the weaker accuracies run [`mathri_exp10m1_p9`](#the-fast-paths). `mathri_exp10m1_p8` (within 2<sup>8</sup> ulp, no axiom; `Mathri.Exp10m1.F64.P8.Gen`, `certified` and `noFma`) reuses two whole programs with `expm1`'s generic shape ([expm1.md](expm1.md#the-pn-tiers); `e10m1PnFn`, `Mathri/Exp10m1/F64/PnFn.lean`):

    |x| < 2^-7          mathri_exp10m1_p0(x)
    otherwise           mathri_exp10_p1(x) - 1

From `2^-7` up in magnitude `10^x ≤ 57·|10^x - 1|` (`e10_le_57`), so `exp10_p1`'s 2 ulp and the subtraction give `114·2 + 2 = 230` ulp. Overflow: `10^x - 1 ≥ 2^1024` puts `x·log 10` above `1024·log 2`, where `exp10` gives `+∞`; below it no binary64 `x` has `10^x` between `2^1024` and `2^1024 + 1` (`e10_dom`). Without FMA both parts are their FMA-free programs. In the directed modes the tier runs behind the mode guard, as `p0`. `exp10` has no program faster than `p1`, so `exp10m1` has no aggressive tier.

## Correct rounding

`mathri_exp10m1_cr` (`Mathri/Exp10m1/F64/CR/Fn.lean`, `crFn`), one program with FMA and one without, each its own term. Its paths:

    x = ±0                         y = x
    0 < |x| < 2^-480               the accurate path (underflow when the result is subnormal)
    2^-480 ≤ |x| < 2^-55           the tiny path, Ziv's test
    2^-55 ≤ |x| < 0x1.bp-6         the polynomial path, Ziv's test
    -0x1.041704c068efp4 < x < 0x1.34413509f79ffp8   the exp path, Ziv's test
    x ≥ 0x1.34413509f79ffp8        +∞, overflow
    x ≤ -0x1.041704c068efp4        -1 + 2^-60, which rounds to -1 (inexact)
    NaN, +∞, -∞                    NaN, +∞, -1

The fast paths keep `z = x·log 10` as `zh + zl`, `zh = RN(x·C1H)`, `zl = (x·C1H - zh) + x·C1L` (`C1H + C1L ≈ log 10`; the exact error by an FMA, or Dekker's product without FMA), and give Ziv's test a triple `(s, l, w)` of `expm1`'s ([expm1.md](expm1.md)): the tiny path `s = zh`, `l = zl + zh·zh/2`, `w = |zh|·2^-100`; the polynomial path `expm1`'s polynomial pair on `zh`, with `l += zl + zl·s` (since `e^z - 1 = (e^zh - 1) + e^zh·(e^zl - 1)`) and `w = 2·w0 + |zh|·2^-100`; the exp path `expm1`'s exp path on the kernel of `exp10` (`X = x·log2 10`), which drops `2^-ie` from `x = 300` up. Below `2^-480` the products of the tiny path would leave the normal range, so the accurate path takes the input directly.

The accurate path (`exp10m1_accurate`, `Mathri/Exp10m1/F64/CR/LinAcc.lean`, a Lin word program as `expm1`'s) has three parts:

* `|x| < 1/32`: the series. The word of `x·2^512` (exact) gives `Z ≈ 2^128·|x|·log 10` from a 128-bit `log 10`; `e^z - 1 = z·(1 + s·He(s) ± z·Ho(s))`, `s = z²`, with even and odd Horner schemes of nine 128-bit coefficients each, `⌊2^128/(2i+3)!⌋` and `⌊2^128/(2i+2)!⌋`; the result is rounded half up on the binary64 grid (`exp2`'s `a64Out`), and the sign bit of `x` is put back. The whole sum lies within `2^-124·|10^x - 1|` below it (`Mathri/Exp10m1/F64/CR/AccSF.lean`, `AccSN.lean`; the series against `e^z` in `AccSSer.lean`), and the axiom rounds it (`AccSPath.lean`, `accPath_S`).
* `|x| ≥ 1/32`: `expm1`'s differences of `2^X` (`emAccP`, `emAccN`) on `exp10`'s reduction of `X = x·log2 10` (`Mathri.Exp10.gRedE10Y`) (`AccPN.lean`, `accPath_P`, `accPath_N`).
* `x = 16`: `10^16 - 1` is a midpoint, so the program returns `10^16 + (-1)` (an opaque `-1`), which rounds as `RN(10^16 - 1)` (`accPath_16`).

`accPath` (`Mathri/Exp10m1/F64/CR/AccPath.lean`) proves the accurate path correctly rounded on every finite `x ≠ 0` it can be called on.

The fast paths each end in Ziv's test, which either returns `RN(10^x - 1)` or calls the accurate path:

* the exp path (`CR/ExpPath.lean`, `crExpF_spec`): `expm1`'s analysis (`Mathri.Expm1.emExpPair`) with `2^X = 10^x` for `e^x`; from `|x| ≥ 27/1024`, `10^|x| ≥ 33/32` keeps `Y = |2^(X-ie) - 2^-ie| ≥ 1/64`, and from `x = 300` up `ie ≥ 996`, so the dropped `2^-ie` is below `2^-200`;
* `zh + zl` (`CR/Small.lean`, `zPair_spec`) lies within `2^-103·|x|` of `x·log 10` from `|x| ≥ 2^-480` up; `zl`'s exact error is the same lemma with FMA and with Dekker's product (`Mathri.F64.fmsN_spec`). Ziv's test there (`smZiv_spec`) has the slack `2^-1000` instead of `expm1`'s `2^-200`: the width `|zh|·2^-100` may be near `2^-579`, and every rounding error is relative since every operand stays normal;
* the tiny path (`CR/TinyPath.lean`, `crTinyF_spec`): `e^z - 1 = z + z²/2` within `|z|³/4`, `|z| < 2^-53`; the whole error is below `6·2^-103·|x|`, the width at least `18·2^-103·|x|`;
* the polynomial path (`CR/PolyPath.lean`, `crPolyF_spec`): `expm1`'s polynomial pair on `zh` (`Mathri.Expm1.emPolyP_spec`) is within `δ0 ≤ w0` of `e^zh - 1`; the correction adds `|d|·|s - (e^zh - 1)| ≤ δ0/20` (`s = RN(zh + RN(zh²/2))`, `s_err`) and terms below `0.6·2^-100·|x|`, which the second `w0` and `|zh|·2^-100` cover.

`crG_fin` (`CR/Shell.lean`) sorts a finite input into its path and shows that the accurate path is proved wherever it can be called; below `x·log2 10 < -54`, `-1` is `RN(10^x - 1)` (`roundAt_lo10`). `crFG_spec` (`CR/Spec.lean`) assembles them for any kernel, Horner scheme and product errors that keep their promises; `crFn_spec` (FMA) and `crnFn_spec` (FMA-free) instantiate them, and `Mathri.Exp10m1.F64.CR.Gen` gives `cr` and `crNoFma`, both under the axiom `Mathri.TMD.exp10m1_tmd` only.

The TMD axiom: `Mathri.TMD.exp10m1_tmd` (`Mathri/Exp10m1/F64/CR/TMD.lean`): `Mathri.TMD.exp10m1_tmd` (`Mathri/Exp10m1/F64/CR/TMD.lean`): for finite `x ≠ 0` with `-0x1.041704c068efp+4 < x`, `10^x - 1 < 2^1024` and `x ≠ 16`, every real within `2^-118·|10^x - 1|` of `10^x - 1` rounds to nearest as `10^x - 1`, on the subnormal grid included. `10^16 - 1` is a midpoint (odd, 54 bits), so `16` is left out; `1 … 15` give binary64 results. It rests on the hard-to-round cases CORE-MATH lists in `src/binary64/exp10m1/exp10m1.wc` (both signs, every binade down to the subnormals). [`tools/tmd_exp10m1.c`](../tools/tmd_exp10m1.c) recomputes every listed input with both signs, the integers `-308 … 308` and the `2^20` inputs around `0`, the lower end, `16` and the upper end (6.7 million inputs, 50 s on two threads): the closest is `0x1.d7bb801f07667p-46` at `2^-114.97·|10^x - 1|`.

    cc -O2 -o tmd_exp10m1 tools/tmd_exp10m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp10m1 core-math/src/binary64/exp10m1/exp10m1.wc   # prints OK and exits with 0

## Directed rounding modes

With FMA and `|x| < 307`, `exp10m1` first runs the program of [`expm1`](expm1.md#directed-rounding-modes) in the caller's mode, on `x·ln 10` as a double-double and with the kernel of `exp10_cr` ([`Mathri/Exp10m1/F64/AnyMode/`](../Mathri/Exp10m1/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)); `cr` from 2<sup>-56</sup> on. What follows is about the other inputs of `cr`, and those its test leaves undecided.

Without FMA, outside round-to-nearest, the `pN` run that program on every finite `x` with `exp10`'s FMA-free kernel of the mode, faithful with no axiom; `cr` first tries its rounding test on it from 2<sup>-1021</sup> on, and `_in` a two-ended test, going behind the mode switch where it does not decide ([`Mathri/Exp10m1/F64/AnyMode/NoFma/`](../Mathri/Exp10m1/F64/AnyMode/NoFma/)).

`mathri_exp10m1_in` ([`Mathri/Exp10m1/F64/IN/`](../Mathri/Exp10m1/F64/IN)) promises a strict enclosure of `10^x - 1` (`Exp10m1Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Exp10m1.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own; `#print axioms` gives Lean's three and `Mathri.TMD.exp10m1_in_tmd`). As an entry `exp10m1` of `Mathri.Registry.dirs64` (type-checked, not yet wired), `mathri_exp10m1_cr` takes in round-down, round-up and round-toward-zero the end of it that the mode selects, as `expm1` does ([expm1.md](expm1.md#directed-rounding-modes)). It keeps `cr`'s shell, fast paths and kernels, and replaces Ziv's test and the rounding by `expm1`'s step toward zero (`IN/Fn.lean`):

    x = ±0                         [x, x]
    0 < |x| < 2^-480               the accurate path
    2^-480 ≤ |x| < 2^-55           the tiny path, then the step
    2^-55 ≤ |x| < 0x1.bp-6         the polynomial path, then the step
    -0x1.041704c068efp4 < x < 0x1.34413509f79ffp8   the exp path, then the step; else
                                   [10^n - 1, 10^n - 1] at x = n = 1 … 15, otherwise the accurate path
    x ≥ 0x1.34413509f79ffp8        the largest finite binary64   (10^x - 1 ≥ 2^1024: [MAX, +∞])
    x ≤ -0x1.041704c068efp4        -1 + 2^-53                    ([-1, -1 + 2^-53])
    +∞, -∞, NaN                    [+∞, +∞], [-1, -1], [NaN, NaN]

The integers `1 … 15` take one test and two loads (`IN/Fn.lean`, `exIR`): the slot `(bits(x) - bits(1)) >> 48` modulo 128 of the table `exTabX` holds the word of the integer that lands there (`0` elsewhere), and `x` is exact when its word equals it; the same slot of `exTabY` holds `10^n - 1`.

Every other branch gives a strict truncation `z` of `10^x - 1`, and `endsSF(z, bits z)` the two binary64 numbers around it (`IN/Shell.lean`, `zok_encl`). The step on `cr`'s triple `(s, l, w)`: `y = s + l`, `d = (s - y) + l`; if `|d| > w` (on the magnitude words) `y`, or the binary64 next to it toward zero when `d` has the other sign (`stepZ`). The triples of the tiny and polynomial paths meet `SmOK` (`CR/Small.lean`; `tinyP_ok`, `polyP_ok`, from which `cr`'s `crTinyF_spec` and `crPolyF_spec` now follow), and `smZS_trunc` (`IN/Step.lean`) shows the step truncates `10^x - 1` there with the slack `2^-1000`; on the exp path `expm1`'s `emExpStep_trunc` does, on `ExpOK10` (`expP_ok`, `e10ExpStep_trunc`). The integers `1 … 15` give binary64 results, which no step can truncate strictly; the exp path checks their words only after its test fails.

The accurate path (`exp10m1_accurate_in`, `IN/LinAcc.lean`, `IN/AccPath.lean`) is `cr`'s with a truncating output: the series rounds toward zero on the binary64 grid (`a64OutIn`, `IN/OutZ.lean`, `outZ_trunc`) and the sign bit of `x` is put back; the differences of `2^X` use `expm1`'s truncating outputs (`emAccPZW`, `emAccNZW`). Before them it compares the word of `x` with the 2 inputs the axiom lists and returns the listed end toward zero for them. `accZ_trunc` proves it truncates `10^x - 1` strictly on every finite `x ≠ 0` it can be called on but `1 … 15`.

The axiom `Mathri.TMD.exp10m1_in_tmd` ([`Mathri/Exp10m1/F64/IN/TMD.lean`](../Mathri/Exp10m1/F64/IN/TMD.lean)): for every finite `x ≠ 0` with `-0x1.041704c068efp4 < x`, `10^x - 1 < 2^1024`, not one of the integers `1 … 15` and not listed, no binary64 lies within 2<sup>-118</sup>·|10<sup>x</sup> - 1| of `10^x - 1`. Two inputs come closer, `0x1.75f49c6ad3badp+0` and `-0x1.1416c72a588a6p-1`; the axiom gives for each the two adjacent binary64 numbers `10^x - 1` lies strictly between. [`tools/tmd_exp10m1.c`](../tools/tmd_exp10m1.c) `in` recomputes the inputs of `cr`'s audit and the brackets of the listed inputs: of 10936750 inputs the closest of the others is `0x1.d7d271ab4eeb4p-2`, at 2<sup>-117.832</sup>·|10<sup>x</sup> - 1| (about 50 seconds on 2 threads).

    ./tmd_exp10m1 in core-math/src/binary64/exp10m1/exp10m1.wc   # prints OK and exits with 0

## Tests

Against CORE-MATH's `cr_exp10m1` (MPFR `mpfr_exp10m1` on mismatch), round-to-nearest: every input of `exp10m1.wc` with both signs, the edges (every threshold of the program ±64 words, the quarter-integers in `[-100, 100]`, the powers of two from `2^-1074`) and 10^9 random inputs (value-uniform on `[-20, 309]`, on `[-1/2, 1/2]`, word-uniform, `|x| ≤ 2^-7`, log-uniform down to the subnormals): `p0` with and without FMA faithful everywhere (at most 1 ulp from the correctly rounded result), the SPMD `_x2`, `_x4`, `_x8` equal to the scalar.

`mathri_exp10m1_cr`, with and without FMA: every input of `exp10m1.wc` with both signs, the edges and 1.2·10^8 random inputs (value-uniform, word-uniform and log-uniform down to the subnormals), round-to-nearest, bit-exact against CORE-MATH, with the SPMD `_x2`, `_x4`, `_x8` equal to the scalar; the accurate path alone on 4·10^7 random inputs. The C printed from `Mathri.Exp10m1.F64.CR.Gen` is byte-identical to the tested C, and a re-run of it (every `exp10m1.wc` input with both signs, the edges, 2·10^7 random inputs) gives the same result. The flags match CORE-MATH's except the invalid flag on a signaling NaN.

Earlier timings of `cr` with a standalone harness on a loaded machine (core cycles, latency / throughput and `_x8` throughput per element, round-to-nearest), on two input ranges:

| Function | `\|x\| ≤ π/2` | `\|x\| ≤ 0.02` |
|---|---|---|
| `mathri_exp10m1_cr` | 57.8 / 13.4, x8 24.2 | 52.6 / 13.1, x8 11.6 |
| `mathri_exp10m1_cr` (FMA-free) | 70.9 / 14.4, x8 28.1 | 71.8 / 21.4, x8 16.0 |
| CORE-MATH `cr_exp10m1` | 72.7 / 16.5 | 57.8 / 16.4 |
| `mathri_expm1_cr` (for comparison) | 58.0 / 14.4, x8 25.7 | 44.6 / 8.7, x8 6.5 |

The accurate path takes about 90 ns.

`mathri_exp10m1_in`, with and without FMA, on the C printed from `Mathri.Exp10m1.F64.IN.Gen` (a scratch harness): `lo` is CORE-MATH's round-down result, `hi` its round-up result, and the end toward zero its round-toward-zero result, on `exp10m1.wc` of both signs, the listed inputs, the edges (64 words on each side of each threshold, the integers, half-integers and their neighbours from -20 to 310, the powers of two from `2^-1074`) and `10^8` random inputs (value-uniform on `[-20, 310]`, uniform on the polynomial range, random words, log-uniform from `2^-60` and from `2^-1074`): 0 differences in 100463631 inputs; the SPMD `_x2`, `_x4`, `_x8` agree with the scalar function.

Timings of `_in` (latency / throughput in cycles on `|x| ≤ π/2`, the minimum of 5 runs in each of two passes, on the loaded machine, with `cr` again next to it):

| Function | `\|x\| ≤ π/2` |
|---|---|
| `mathri_exp10m1_in` | 92.7 / 28.3, x2 32.2, x4 33.0, x8 31.4 |
| `mathri_exp10m1_in` (FMA-free) | 109 / 30.3, x2 35.8, x4 36.6, x8 34.4 |
| `mathri_exp10m1_cr` (same run) | 74.3 / 23.1 |
| `mathri_exp10m1_cr` (FMA-free, same run) | 87.1 / 25.4 |
| CORE-MATH `cr_exp10m1` (same run) | 75.0 / 30.1 |
