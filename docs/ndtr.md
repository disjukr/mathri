# `mathri_ndtr_*`, `mathri_ndtrf_*`: the normal distribution function

`Φ(x) = 1/√(2π)·∫_{-∞}^x e^(-t²/2) dt` (`Mathri.Special.Ndtr.ndtr`), which is `erfc(-x/√2)/2` (`Mathri.Special.Ndtr.ndtr_eq_erfc`, `Mathri/Special/Ndtr/Real.lean`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_cdf_ugaussian_P` | [-π/2, π/2] | 99.6 / 39.8 | 99.7 / 39.8 | 99.7 / 39.8 | 99.9 / 39.7 |
| | All (log-uniform) | 30.5 / 26.7 | 30.9 / 26.8 | 30.8 / 26.8 | 30.2 / 26.8 |
| Cephes `ndtr` | [-π/2, π/2] | 67.3 / 34.0 | 67.5 / 33.5 | 67.3 / 33.5 | 67.0 / 33.4 |
| | All (log-uniform) | 121 / 72.7 | 116 / 61.1 | 91.8 / 62.2 | 88.8 / 49.6 |
| `mathri_ndtr_p5` | [-π/2, π/2] | 93.4 / 33.8<br>(93.3 / 33.8) | 92.9 / 35.0<br>(92.9 / 34.9) | 92.9 / 35.0<br>(92.8 / 35.0) | 92.8 / 34.9<br>(92.9 / 34.9) |
| | All (log-uniform) | 23.0 / 17.8<br>(23.0 / 18.0) | 23.8 / 18.9<br>(23.9 / 19.0) | 23.7 / 18.9<br>(23.8 / 19.1) | 23.7 / 18.9<br>(23.9 / 19.0) |
| `mathri_ndtr_p5_x2` | [-π/2, π/2] | 122 / 27.1<br>(122 / 27.1) | 122 / 27.9<br>(122 / 27.9) | 122 / 27.9<br>(122 / 27.8) | 122 / 27.9<br>(122 / 27.8) |
| | All (log-uniform) | 34.0 / 11.7<br>(34.1 / 11.7) | 34.2 / 13.2<br>(34.0 / 13.2) | 34.1 / 13.2<br>(34.1 / 13.2) | 34.2 / 13.2<br>(34.0 / 13.2) |
| `mathri_ndtr_p5_x4` | [-π/2, π/2] | 153 / 24.1<br>(152 / 23.8) | 160 / 25.4<br>(160 / 25.3) | 160 / 25.4<br>(160 / 25.3) | 160 / 25.4<br>(160 / 25.3) |
| | All (log-uniform) | 55.2 / 6.3<br>(55.2 / 6.3) | 66.1 / 7.9<br>(66.1 / 8.0) | 66.2 / 7.9<br>(66.2 / 7.9) | 66.1 / 7.9<br>(66.2 / 7.9) |
| `mathri_ndtr_p5_x8` | [-π/2, π/2] | 201 / 20.7<br>(201 / 20.7) | 212 / 21.4<br>(212 / 21.5) | 211 / 21.4<br>(212 / 21.5) | 212 / 21.4<br>(212 / 21.5) |
| | All (log-uniform) | 75.7 / 5.9<br>(75.7 / 5.9) | 85.1 / 6.8<br>(85.1 / 6.8) | 85.0 / 6.8<br>(85.1 / 6.8) | 85.1 / 6.8<br>(85.1 / 6.8) |
| GSL `gsl_cdf_ugaussian_P` | [-π/2, π/2] | 106 / 41.9 | 106 / 42.0 | 106 / 41.8 | 106 / 41.7 |
| | All (log-uniform) | 42.0 / 30.1 | 42.0 / 30.2 | 42.0 / 30.2 | 42.0 / 30.3 |
| Cephes `ndtrf` | [-π/2, π/2] | 70.2 / 31.2 | 70.9 / 30.2 | 71.5 / 30.5 | 70.8 / 30.2 |
| | All (log-uniform) | 52.1 / 28.7 | 52.3 / 28.5 | 52.4 / 28.4 | 52.4 / 28.5 |
| `mathri_ndtrf_cr` | [-π/2, π/2] | 93.7 / 29.8<br>(93.6 / 29.8) | 93.6 / 30.0<br>(93.7 / 30.1) | 93.6 / 30.0<br>(93.6 / 30.0) | 93.7 / 29.9<br>(93.7 / 29.9) |
| | All (log-uniform) | 36.4 / 20.9<br>(36.5 / 20.9) | 36.4 / 20.9<br>(36.4 / 20.9) | 36.4 / 20.9<br>(36.5 / 20.9) | 36.4 / 20.9<br>(36.4 / 20.8) |
| `mathri_ndtrf_cr_x4` | [-π/2, π/2] | 140 / 23.2<br>(141 / 23.1) | 140 / 23.3<br>(141 / 23.4) | 140 / 23.3<br>(141 / 23.3) | 140 / 23.3<br>(140 / 23.3) |
| | All (log-uniform) | 88.0 / 14.3<br>(88.2 / 14.5) | 88.2 / 14.3<br>(88.0 / 14.3) | 87.9 / 14.3<br>(88.0 / 14.2) | 87.9 / 14.3<br>(88.2 / 14.5) |
| `mathri_ndtrf_cr_x8` | [-π/2, π/2] | 219 / 21.6<br>(219 / 21.6) | 219 / 21.7<br>(218 / 21.7) | 218 / 21.7<br>(219 / 21.8) | 218 / 21.7<br>(219 / 21.5) |
| | All (log-uniform) | 152 / 12.5<br>(151 / 12.4) | 152 / 12.5<br>(151 / 12.6) | 152 / 12.5<br>(152 / 12.6) | 151 / 12.5<br>(152 / 12.5) |
| `mathri_ndtrf_cr_x16` | [-π/2, π/2] | 336 / 19.9<br>(338 / 19.8) | 336 / 19.6<br>(336 / 19.7) | 338 / 19.9<br>(337 / 19.8) | 336 / 19.9<br>(338 / 19.8) |
| | All (log-uniform) | 231 / 12.6<br>(231 / 12.7) | 232 / 12.7<br>(232 / 12.7) | 231 / 12.6<br>(231 / 12.6) | 232 / 12.6<br>(231 / 12.6) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_ndtrf_cr` | correctly rounded in every rounding mode | `Mathri.TMD.ndtrf_cell` |
| `mathri_ndtrf_pN` | run `mathri_ndtrf_cr` | the same |
| `mathri_ndtrf_in` | the strict enclosure in every rounding mode | the same |
| `mathri_ndtr_pN`, `N ≥ 5` | within `2^5` ulp (`mathri_ndtr_p5`) | no axiom |

Every finite input has a finite result, `1/2` at `±0`; `+∞` gives `1`, `-∞` gives `+0`, NaN gives NaN. The programs have no FMA: the same code serves both ladders.

## The binary32 program

`mathri_ndtrf_cr` evaluates `Φ` in binary64 and rounds once to binary32 (`Mathri/Special/Ndtr/F32/Fn.lean`), on `a = |x|` and `t = a·K`, `K` the binary64 nearest `1/√2`:

    a < 2^-26:              y = 1/2 at ±0, else 1/2 ± 2^-41
    a < 0x1.3cc8aap-1:      y = 1/2 ± (t·Q(t·t))/2         Q: erff's polynomial below 7/16 (docs/erff.md)
    otherwise:              r = E·P/2 ≈ Φ(-a)
                            E ≈ e^(-a²/2)                  a²/2 exact; exp's table and polynomial of every mode
                            i = ⌊16t⌋ - 7,  h = t - (2i + 15)/32    exact, |h| ≤ 1/32
                            P = P_i(h) ≈ erfcx t           erfcf's cells (docs/erfcf.md)
                            y = r (x < 0), 1 - r (x > 0)
    x ≤ -0x1.c76074p3:      y = 2^-200                     Φ(x) < 2^-150
    x ≥ 0x1.64p2:           y = 1 - 2^-40                  1 - 2^-25 < Φ(x) < 1

`erfc(a/√2)` taken from the rounded `t` would multiply the relative error of `t` by `2t² ≈ 200`. The split `Φ(-a) = e^(-a²/2)·erfcx(a/√2)/2` does not: `a²/2` is exact in binary64, and `erfcx` changes by a relative `4δ` at most when its argument changes by a relative `δ` (`Mathri.Real.abs_erfcx_add_sub_le`, from `erfcx t ≥ 2/√π·t/(1 + 2t²)`). No new certificate is needed: the cells of `erfcf` and the polynomial of `erff` are proved for every real argument of their range.

The thresholds `0x1.3cc8aap-1` and `0x1.c76074p3` are the least binary32 above `7/16·√2` and `161/16·√2`: no binary32 is near enough to either for the rounding of `t` to carry it across.

For `2^-26 ≤ |x|`, `-0x1.c76074p3 < x < 0x1.64p2`, `y` is within `2^-48·Φ(x)` of `Φ(x)` in every rounding mode (`Mathri.Special.Ndtr.ndtrK_spec`, `Mathri/Special/Ndtr/F32/Kernel.lean`).

## The binary64 program

`mathri_ndtr_p5` (`Mathri/Special/Ndtr/F64/P5/Fn.lean`) uses the same split in binary64, on `a = |x|` and `z = a·K` rounded:

    a < 2^-60:              1/2
    z < 7/16:               1/2 ± erfSmall(z)/2            erff's polynomial, within 2^-50
    a < 38.5:               r ≈ Φ(-a), then r (x < 0) or 1 - r (x > 0)
    otherwise:              0 (x < 0) or 1 (x > 0)         Φ(-38.5) < 2^-1074

`r = E·C/2·E`: `a² = p + e` exactly (`Mathri/Special/Ndtr/F64/Square.lean`), `E ≈ e^(-p/4)` stays far from the subnormal range, and `C` is `erfcx z` from the binary64 cells of `erfc`, times `1 - e/2`. The error of `r` is at most `26·2^-53·Φ(-a)` and half the least subnormal (`Mathri.Special.Ndtr.big64_spec`), so that `2^5` ulp holds with room but no smaller power of two follows from this proof. The theorem is for round-to-nearest.

Outside round-to-nearest, `_p5` runs a program of its own in the caller's mode, with no FMA and no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/Ndtr/F64/AnyMode/NoFma.lean)).

## The axiom

`Mathri.TMD.ndtrf_cell` (`Mathri/Special/Ndtr/F32/CR/TMD.lean`): for every binary32 `x` of that range, either `x` is listed with the cell of `Φ(x)` between binary32 values and midpoints, or no such point lies within `2^-48·Φ(x)` of `Φ(x)`. [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR, and its output is the list. The program returns a binary64 inside the listed cell for the inputs listed (a perfect hash on the word of `x`).

The same shell (`Mathri/Special/Ndtr/F32/ShellFn.lean`, `Shell.lean`) and the same tool serve [`expx2f`](expx2.md), [`expmx2f`](expmx2.md) and [`npdff`](npdf.md). [`tools/gen_ndtrf.py`](../tools/gen_ndtrf.py) writes the modules of the four functions that hold the exceptions.

## Tests

`tests/ext_ndtr.c` compares the functions with MPFR's `erfc` at 320 bits (`tools/check_ext.py`).
