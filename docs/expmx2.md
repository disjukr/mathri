# `mathri_expmx2f_*`, `mathri_expmx2_*`: `e^(-x²)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Cephes `expx2` | [-π/2, π/2] | 216 / 109 | 217 / 105 | 216 / 109 | 217 / 107 |
| | All (log-uniform) | 169 / 85.9 | 163 / 77.3 | 138 / 75.9 | 135 / 64.5 |
| `mathri_expmx2_p0` | [-π/2, π/2] | 75.0 / 13.5<br>(75.0 / 13.5) | 152 / 154<br>(152 / 154) | 152 / 154<br>(152 / 154) | 152 / 154<br>(152 / 154) |
| | All (log-uniform) | 22.6 / 17.5<br>(22.4 / 17.6) | 108 / 108<br>(107 / 108) | 107 / 108<br>(107 / 108) | 107 / 108<br>(108 / 108) |
| `mathri_expmx2_p0_x2` | [-π/2, π/2] | 78.2 / 10.9<br>(78.2 / 10.9) | 160 / 81.8<br>(160 / 81.5) | 160 / 81.8<br>(160 / 82.3) | 160 / 81.8<br>(160 / 81.7) |
| | All (log-uniform) | 30.0 / 11.0<br>(30.0 / 11.0) | 112 / 56.3<br>(112 / 56.3) | 112 / 56.2<br>(112 / 56.3) | 112 / 56.3<br>(112 / 56.3) |
| `mathri_expmx2_p0_x4` | [-π/2, π/2] | 104 / 10.6<br>(104 / 10.6) | 195 / 47.2<br>(196 / 47.3) | 195 / 47.1<br>(196 / 47.3) | 195 / 47.3<br>(196 / 47.3) |
| | All (log-uniform) | 48.8 / 4.9<br>(49.0 / 4.9) | 142 / 32.3<br>(142 / 32.3) | 142 / 32.3<br>(142 / 32.3) | 142 / 32.3<br>(142 / 32.4) |
| `mathri_expmx2_p0_x8` | [-π/2, π/2] | 117 / 9.6<br>(117 / 9.7) | 223 / 27.6<br>(224 / 27.6) | 224 / 27.6<br>(224 / 27.6) | 224 / 27.6<br>(223 / 27.7) |
| | All (log-uniform) | 55.8 / 4.0<br>(55.3 / 4.0) | 155 / 18.1<br>(155 / 18.1) | 155 / 18.1<br>(154 / 18.1) | 155 / 18.1<br>(155 / 18.1) |
| `mathri_expmx2f_cr` | [-π/2, π/2] | 56.0 / 8.0<br>(56.0 / 8.0) | 56.0 / 7.4<br>(55.9 / 7.4) | 56.0 / 7.4<br>(55.9 / 7.4) | 56.0 / 7.4<br>(55.9 / 7.4) |
| | All (log-uniform) | 25.3 / 19.1<br>(25.2 / 19.1) | 24.7 / 18.3<br>(24.7 / 18.4) | 24.5 / 18.4<br>(24.6 / 18.4) | 24.9 / 18.3<br>(24.6 / 18.4) |
| `mathri_expmx2f_cr_x4` | [-π/2, π/2] | 69.5 / 8.0<br>(69.5 / 8.0) | 69.5 / 8.0<br>(69.5 / 8.0) | 69.4 / 8.0<br>(69.4 / 8.0) | 69.4 / 8.0<br>(69.5 / 8.0) |
| | All (log-uniform) | 62.8 / 9.9<br>(62.7 / 10.0) | 62.8 / 10.0<br>(63.0 / 10.1) | 62.9 / 10.0<br>(63.0 / 10.1) | 62.7 / 10.0<br>(62.8 / 9.9) |
| `mathri_expmx2f_cr_x8` | [-π/2, π/2] | 109 / 7.7<br>(108 / 7.8) | 109 / 7.7<br>(109 / 7.8) | 109 / 7.7<br>(109 / 7.8) | 109 / 7.7<br>(109 / 7.8) |
| | All (log-uniform) | 107 / 8.5<br>(106 / 8.6) | 107 / 8.6<br>(107 / 8.7) | 107 / 8.6<br>(107 / 8.5) | 107 / 8.5<br>(107 / 8.6) |
| `mathri_expmx2f_cr_x16` | [-π/2, π/2] | 153 / 7.7<br>(148 / 7.5) | 151 / 7.8<br>(148 / 7.5) | 151 / 7.8<br>(148 / 7.4) | 151 / 7.7<br>(148 / 7.5) |
| | All (log-uniform) | 164 / 8.6<br>(156 / 7.9) | 161 / 8.4<br>(156 / 7.7) | 161 / 8.4<br>(156 / 7.7) | 161 / 8.5<br>(155 / 8.2) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_expmx2f_cr` | correctly rounded in every rounding mode | `Mathri.TMD.expmx2f_cell` |
| `mathri_expmx2f_pN` | run `mathri_expmx2f_cr` | the same |
| `mathri_expmx2f_in` | the strict enclosure in every rounding mode | the same |
| `mathri_expmx2_p0` | within 1 ulp | no axiom |

`±0` give `1`, `±∞` give `+0`, NaN gives NaN. The binary32 programs have no FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Expmx2/F32/Fn.lean`):

    a < 2^-13:            y = 1 at ±0, else 1 - 2^-40
    a < 10.25:            y = E ≈ e^(-a²)        a² exact; exp's table and polynomial of every mode
    otherwise:            y = 2^-200             e^(-a²) < 2^-150

For `2^-13 ≤ |x| < 10.25`, `y` is within `5·2^-54` of the exact value, relatively, in every rounding mode (`Mathri/Special/Expmx2/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.expmx2f_cell` (`Mathri/Special/Expmx2/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-50` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_expmx2_p0` (`Mathri/Special/Expmx2/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by one FMA or, in the FMA-free program, Dekker's product, and `-p - e` goes to the kernel of `exp_p0`: on FMAs (`Mathri.Exp.efKer64F`, `Mathri/Special/Expx2/F64/Fma.lean`) in `Gen.p0`, without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`) in `Gen.p0NoFma`. That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `1` below `2^-28`; `+0` from `27.2890625` on, where `e^(-a²) < 2^-1074`.

## Tests

`tests/ext_expmx2.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).
