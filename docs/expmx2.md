# `mathri_expmx2f_*`, `mathri_expmx2_*`: `e^(-x²)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `expx2` | [-π/2, π/2] | 216 / 109 | 217 / 105 | 216 / 109 | 217 / 107 |
| | All (log-uniform) | 169 / 85.9 | 163 / 77.3 | 138 / 75.9 | 135 / 64.5 |
| `mathri_expmx2_p0` | [-π/2, π/2] | 75.5 / 13.4<br>(75.7 / 13.4) | 151 / 152<br>(151 / 154) | 152 / 153<br>(152 / 154) | 152 / 154<br>(152 / 154) |
| | All (log-uniform) | 22.5 / 17.4<br>(22.5 / 17.5) | 108 / 108<br>(108 / 108) | 108 / 108<br>(108 / 108) | 108 / 108<br>(108 / 108) |
| `mathri_expmx2_p0_x2` | [-π/2, π/2] | 78.1 / 10.8<br>(78.2 / 10.8) | 160 / 81.6<br>(159 / 81.6) | 160 / 81.3<br>(159 / 81.6) | 160 / 81.2<br>(159 / 81.8) |
| | All (log-uniform) | 30.0 / 11.0<br>(29.9 / 10.9) | 112 / 56.2<br>(112 / 56.2) | 112 / 56.2<br>(112 / 56.2) | 112 / 56.0<br>(112 / 56.2) |
| `mathri_expmx2_p0_x4` | [-π/2, π/2] | 104 / 10.9<br>(104 / 10.9) | 195 / 47.7<br>(196 / 47.7) | 196 / 47.6<br>(196 / 47.4) | 196 / 47.6<br>(195 / 47.7) |
| | All (log-uniform) | 48.7 / 5.1<br>(48.6 / 5.1) | 143 / 32.9<br>(143 / 32.9) | 143 / 32.9<br>(143 / 32.9) | 143 / 32.9<br>(143 / 32.9) |
| `mathri_expmx2_p0_x8` | [-π/2, π/2] | 116 / 11.0<br>(117 / 11.2) | 239 / 29.3<br>(239 / 29.2) | 238 / 29.3<br>(238 / 29.3) | 239 / 29.3<br>(239 / 29.3) |
| | All (log-uniform) | 56.0 / 4.3<br>(56.2 / 4.3) | 158 / 18.5<br>(158 / 18.6) | 158 / 18.8<br>(157 / 18.7) | 157 / 18.6<br>(158 / 18.7) |
| `mathri_expmx2f_cr` | [-π/2, π/2] | 55.9 / 7.3<br>(56.1 / 8.0) | 56.0 / 8.0<br>(55.9 / 7.3) | 56.0 / 8.0<br>(55.9 / 7.4) | 56.0 / 8.0<br>(55.9 / 7.3) |
| | All (log-uniform) | 24.3 / 18.5<br>(25.0 / 19.3) | 24.9 / 19.3<br>(24.3 / 18.7) | 25.1 / 19.3<br>(24.5 / 18.6) | 25.1 / 19.3<br>(24.6 / 18.6) |
| `mathri_expmx2f_cr_x4` | [-π/2, π/2] | 72.0 / 8.7<br>(71.8 / 8.7) | 72.1 / 8.7<br>(72.0 / 8.7) | 71.8 / 8.7<br>(72.1 / 8.7) | 71.9 / 8.7<br>(72.0 / 8.7) |
| | All (log-uniform) | 64.6 / 10.2<br>(64.4 / 10.3) | 64.6 / 10.2<br>(64.3 / 10.2) | 64.4 / 10.3<br>(64.3 / 10.3) | 64.3 / 10.3<br>(64.7 / 10.2) |
| `mathri_expmx2f_cr_x8` | [-π/2, π/2] | 117 / 8.4<br>(117 / 8.3) | 117 / 8.4<br>(117 / 8.4) | 117 / 8.4<br>(117 / 8.4) | 117 / 8.4<br>(117 / 8.4) |
| | All (log-uniform) | 109 / 8.6<br>(109 / 8.5) | 109 / 8.8<br>(109 / 8.7) | 109 / 8.8<br>(109 / 8.7) | 109 / 8.6<br>(109 / 8.9) |
| `mathri_expmx2f_cr_x16` | [-π/2, π/2] | 168 / 8.6<br>(168 / 8.8) | 169 / 8.6<br>(169 / 8.8) | 170 / 8.6<br>(169 / 8.6) | 169 / 8.6<br>(169 / 8.7) |
| | All (log-uniform) | 166 / 8.3<br>(166 / 8.6) | 167 / 8.7<br>(165 / 8.6) | 167 / 8.7<br>(165 / 8.7) | 167 / 8.8<br>(166 / 8.7) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expmx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expmx2f_cell` |
| `mathri_expmx2f_pN` | run `mathri_expmx2f_cr` | the same |
| `mathri_expmx2f_in` | the strict enclosure in every rounding mode | the same |
| `mathri_expmx2_p0` | within 1 ulp | no axiom |

`±0` give `1`, `±∞` give `+0`, NaN gives NaN. No program has FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Expmx2/F32/Fn.lean`):

    a < 2^-13:            y = 1 at ±0, else 1 - 2^-40
    a < 10.25:            y = E ≈ e^(-a²)        a² exact; exp's table and polynomial of every mode
    otherwise:            y = 2^-200             e^(-a²) < 2^-150

For `2^-13 ≤ |x| < 10.25`, `y` is within `5·2^-54` of the exact value, relatively, in every rounding mode (`Mathri/Special/Expmx2/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.expmx2f_cell` (`Mathri/Special/Expmx2/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-50` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_expmx2_p0` (`Mathri/Special/Expmx2/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by Dekker's product, and `-p - e` goes to the kernel of `exp_p0` without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`). That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `1` below `2^-28`; `+0` from `27.2890625` on, where `e^(-a²) < 2^-1074`.

## Tests

`tests/ext_expmx2.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).
