# `mathri_npdff_*`, `mathri_npdf_*`: `e^(-x²/2)/√(2π)`, the density of the normal distribution

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 84.6 / 31.5 | 65.8 / 20.0 | 65.0 / 18.0 | 65.7 / 20.0 |
| | All (log-uniform) | 46.4 / 28.7 | 43.0 / 26.0 | 42.6 / 25.3 | 43.1 / 25.8 |
| `mathri_npdf_p0` | [-π/2, π/2] | 81.5 / 16.2<br>(81.6 / 16.3) | 158 / 159<br>(158 / 160) | 158 / 159<br>(160 / 161) | 158 / 159<br>(158 / 159) |
| | All (log-uniform) | 22.5 / 17.5<br>(22.4 / 17.4) | 108 / 108<br>(109 / 108) | 108 / 108<br>(108 / 108) | 108 / 108<br>(108 / 108) |
| `mathri_npdf_p0_x2` | [-π/2, π/2] | 82.4 / 12.2<br>(82.4 / 12.2) | 166 / 84.7<br>(166 / 84.5) | 166 / 84.7<br>(166 / 84.2) | 166 / 83.7<br>(167 / 84.7) |
| | All (log-uniform) | 30.1 / 11.0<br>(30.1 / 11.0) | 112 / 56.5<br>(112 / 56.3) | 112 / 56.5<br>(112 / 56.4) | 112 / 56.5<br>(112 / 56.5) |
| `mathri_npdf_p0_x4` | [-π/2, π/2] | 111 / 12.5<br>(111 / 12.4) | 201 / 49.2<br>(200 / 49.1) | 201 / 49.1<br>(201 / 49.3) | 201 / 49.1<br>(201 / 49.4) |
| | All (log-uniform) | 49.3 / 5.2<br>(49.4 / 5.2) | 144 / 32.5<br>(144 / 32.6) | 144 / 32.5<br>(144 / 32.5) | 144 / 32.5<br>(144 / 32.5) |
| `mathri_npdf_p0_x8` | [-π/2, π/2] | 128 / 12.7<br>(129 / 12.7) | 254 / 31.4<br>(254 / 31.3) | 254 / 31.3<br>(254 / 31.4) | 254 / 31.4<br>(253 / 31.4) |
| | All (log-uniform) | 57.3 / 4.5<br>(57.4 / 4.5) | 158 / 18.6<br>(158 / 18.6) | 158 / 18.5<br>(159 / 18.6) | 158 / 18.6<br>(158 / 18.7) |
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 71.7 / 21.0 | 71.7 / 20.0 | 71.5 / 22.0 | 71.4 / 22.0 |
| | All (log-uniform) | 49.7 / 28.5 | 49.3 / 28.0 | 49.2 / 28.9 | 49.2 / 28.9 |
| `mathri_npdff_cr` | [-π/2, π/2] | 62.0 / 8.0<br>(62.0 / 8.0) | 62.0 / 8.1<br>(62.0 / 8.1) | 62.0 / 8.1<br>(62.0 / 8.1) | 62.0 / 8.1<br>(62.0 / 8.1) |
| | All (log-uniform) | 22.9 / 18.8<br>(22.9 / 18.8) | 22.9 / 18.9<br>(22.9 / 18.9) | 22.8 / 18.9<br>(22.9 / 18.8) | 23.1 / 18.9<br>(22.9 / 19.1) |
| `mathri_npdff_cr_x4` | [-π/2, π/2] | 75.3 / 8.3<br>(75.3 / 8.2) | 75.3 / 8.2<br>(75.3 / 8.2) | 75.5 / 8.2<br>(75.2 / 8.3) | 75.3 / 8.2<br>(75.3 / 8.2) |
| | All (log-uniform) | 60.2 / 8.9<br>(60.1 / 8.9) | 60.4 / 8.9<br>(60.2 / 8.9) | 60.3 / 8.9<br>(60.3 / 8.9) | 60.3 / 8.9<br>(60.2 / 9.0) |
| `mathri_npdff_cr_x8` | [-π/2, π/2] | 109 / 7.8<br>(109 / 7.8) | 109 / 7.8<br>(109 / 7.8) | 109 / 7.8<br>(109 / 7.8) | 109 / 7.8<br>(109 / 7.8) |
| | All (log-uniform) | 108 / 8.5<br>(108 / 8.5) | 108 / 8.5<br>(108 / 8.5) | 108 / 8.5<br>(107 / 8.6) | 107 / 8.6<br>(108 / 8.6) |
| `mathri_npdff_cr_x16` | [-π/2, π/2] | 157 / 8.0<br>(155 / 7.8) | 156 / 7.9<br>(155 / 8.0) | 156 / 7.9<br>(155 / 8.0) | 156 / 8.0<br>(156 / 7.9) |
| | All (log-uniform) | 155 / 8.1<br>(155 / 8.1) | 154 / 7.8<br>(154 / 7.9) | 154 / 7.9<br>(155 / 7.9) | 154 / 7.8<br>(155 / 8.0) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_npdff_cr` | correctly rounded in every rounding mode | `Mathri.TMD.npdff_cell` |
| `mathri_npdff_pN` | run `mathri_npdff_cr` | the same |
| `mathri_npdff_in` | the strict enclosure in every rounding mode | the same |
| `mathri_npdf_p0` | within 1 ulp | no axiom |

`±∞` give `+0`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Npdf/F32/Fn.lean`):

    a < 2^-13:            y = C                  the binary64 nearest 1/√(2π)
    a < 14.5:             y = E·C,  E ≈ e^(-a²/2)     a²/2 exact; exp's table and polynomial of every mode
    otherwise:            y = 2^-200             the density is below 2^-150

For `2^-13 ≤ |x| < 14.5`, `y` is within `2^-49` of the exact value, relatively, in every rounding mode (`Mathri/Special/Npdf/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.npdff_cell` (`Mathri/Special/Npdf/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-49` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_npdf_p0` (`Mathri/Special/Npdf/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by Dekker's product, and the density is `e^(-(a²/2 + log √(2π)))`: `p/2 + Lh = s + r` exactly (2Sum), and `-s - (r + (e/2 + Ll))` goes to the kernel of `exp_p0` without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`). That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `C` below `2^-28`; `+0` from `38.5703125` on, where the density is below `2^-1074`.

## Tests

`tests/ext_npdf.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).
