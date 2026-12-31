# `mathri_npdff_*`, `mathri_npdf_*`: `e^(-x²/2)/√(2π)`, the density of the normal distribution

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 84.6 / 31.5 | 65.8 / 20.0 | 65.0 / 18.0 | 65.7 / 20.0 |
| | All (log-uniform) | 46.4 / 28.7 | 43.0 / 26.0 | 42.6 / 25.3 | 43.1 / 25.8 |
| `mathri_npdf_p0` | [-π/2, π/2] | 81.9 / 16.4<br>(81.9 / 16.4) | 158 / 161<br>(158 / 161) | 158 / 160<br>(158 / 161) | 158 / 160<br>(158 / 161) |
| | All (log-uniform) | 22.4 / 17.4<br>(22.2 / 17.0) | 107 / 107<br>(108 / 107) | 107 / 107<br>(108 / 107) | 107 / 107<br>(108 / 107) |
| `mathri_npdf_p0_x2` | [-π/2, π/2] | 82.8 / 12.5<br>(82.8 / 12.5) | 167 / 84.4<br>(167 / 84.4) | 167 / 85.5<br>(167 / 84.3) | 167 / 84.5<br>(167 / 84.3) |
| | All (log-uniform) | 30.3 / 11.0<br>(30.3 / 10.9) | 112 / 56.3<br>(112 / 56.3) | 112 / 56.1<br>(112 / 56.3) | 112 / 56.3<br>(112 / 56.2) |
| `mathri_npdf_p0_x4` | [-π/2, π/2] | 111 / 11.9<br>(111 / 11.9) | 204 / 48.9<br>(204 / 48.9) | 204 / 49.0<br>(204 / 49.0) | 204 / 49.0<br>(204 / 49.0) |
| | All (log-uniform) | 49.6 / 5.2<br>(49.7 / 5.2) | 144 / 32.6<br>(144 / 32.6) | 144 / 32.6<br>(144 / 32.6) | 144 / 32.6<br>(144 / 32.6) |
| `mathri_npdf_p0_x8` | [-π/2, π/2] | 129 / 11.0<br>(129 / 11.0) | 231 / 28.4<br>(231 / 28.4) | 231 / 28.4<br>(231 / 28.4) | 230 / 28.4<br>(231 / 28.4) |
| | All (log-uniform) | 56.7 / 4.2<br>(56.6 / 4.1) | 156 / 18.3<br>(156 / 18.3) | 156 / 18.2<br>(156 / 18.3) | 156 / 18.2<br>(156 / 18.3) |
| GSL `gsl_sf_erf_Z` | [-π/2, π/2] | 71.7 / 21.0 | 71.7 / 20.0 | 71.5 / 22.0 | 71.4 / 22.0 |
| | All (log-uniform) | 49.7 / 28.5 | 49.3 / 28.0 | 49.2 / 28.9 | 49.2 / 28.9 |
| `mathri_npdff_cr` | [-π/2, π/2] | 62.3 / 8.0<br>(62.2 / 8.1) | 62.2 / 8.1<br>(62.3 / 8.0) | 62.2 / 8.1<br>(62.3 / 8.0) | 62.2 / 8.1<br>(62.3 / 8.0) |
| | All (log-uniform) | 23.0 / 18.7<br>(23.5 / 19.2) | 23.4 / 19.2<br>(22.8 / 18.7) | 23.4 / 19.2<br>(22.9 / 18.7) | 23.5 / 19.2<br>(23.1 / 18.7) |
| `mathri_npdff_cr_x4` | [-π/2, π/2] | 74.2 / 8.1<br>(74.0 / 8.1) | 74.0 / 8.1<br>(74.2 / 8.1) | 74.1 / 8.1<br>(74.0 / 8.1) | 74.1 / 8.1<br>(74.2 / 8.1) |
| | All (log-uniform) | 60.5 / 8.9<br>(60.7 / 8.8) | 60.7 / 8.8<br>(60.5 / 8.9) | 60.6 / 9.0<br>(60.5 / 8.8) | 60.7 / 8.8<br>(60.7 / 8.8) |
| `mathri_npdff_cr_x8` | [-π/2, π/2] | 112 / 7.8<br>(112 / 7.8) | 113 / 7.8<br>(112 / 7.8) | 113 / 7.8<br>(112 / 7.8) | 113 / 7.8<br>(112 / 7.8) |
| | All (log-uniform) | 107 / 8.7<br>(107 / 8.6) | 107 / 8.6<br>(107 / 8.7) | 107 / 8.6<br>(107 / 8.7) | 107 / 8.6<br>(107 / 8.7) |
| `mathri_npdff_cr_x16` | [-π/2, π/2] | 148 / 7.6<br>(148 / 7.5) | 148 / 7.5<br>(148 / 7.5) | 149 / 7.5<br>(148 / 7.5) | 148 / 7.6<br>(148 / 7.5) |
| | All (log-uniform) | 152 / 7.6<br>(153 / 7.7) | 153 / 7.4<br>(152 / 7.5) | 153 / 7.5<br>(152 / 7.8) | 153 / 7.9<br>(153 / 7.8) |

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_npdff_cr` | correctly rounded in every rounding mode | `Mathri.TMD.npdff_cell` |
| `mathri_npdff_pN` | run `mathri_npdff_cr` | the same |
| `mathri_npdff_in` | the strict enclosure in every rounding mode | the same |
| `mathri_npdf_p0` | within 1 ulp | no axiom |

`±∞` give `+0`, NaN gives NaN. The binary32 programs have no FMA: the same code serves both ladders. There is no binary64 `_cr` or `_in`: no search of the hardest cases exists.

## binary32

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/Npdf/F32/Fn.lean`):

    a < 2^-13:            y = C                  the binary64 nearest 1/√(2π)
    a < 14.5:             y = E·C,  E ≈ e^(-a²/2)     a²/2 exact; exp's table and polynomial of every mode
    otherwise:            y = 2^-200             the density is below 2^-150

For `2^-13 ≤ |x| < 14.5`, `y` is within `2^-49` of the exact value, relatively, in every rounding mode (`Mathri/Special/Npdf/F32/CR/Spec.lean`, from `Mathri.Exp.expE_spec`). `Mathri.TMD.npdff_cell` (`Mathri/Special/Npdf/F32/CR/TMD.lean`) says that over this range no binary32 value or midpoint lies within `2^-49` of the exact value, relatively, but for the inputs it lists, with their cells: [`tools/tmd_ndtrf_cell.c`](../tools/tmd_ndtrf_cell.c) decided every one of the inputs with MPFR. The program returns a binary64 inside the cell for those. The shell is [`ndtrf`](ndtr.md)'s.

## binary64

`mathri_npdf_p0` (`Mathri/Special/Npdf/F64/P0/Spec.lean`), on `a = |x|`: `a² = p + e` exactly, by one FMA or, in the FMA-free program, Dekker's product, and the density is `e^(-(a²/2 + log √(2π)))`: `p/2 + Lh = s + r` exactly (2Sum), and `-s - (r + (e/2 + Ll))` goes to the kernel of `exp_p0`: on FMAs (`Mathri.Exp.efKer64F`, `Mathri/Special/Expx2/F64/Fma.lean`) in `Gen.p0`, without FMA (`Mathri/Special/Ndtr/F64/ExpDD.lean`) in `Gen.p0NoFma`. That kernel gives `th + fl ≈ 2^(Yh/log 2 - ie)` for the high part `Yh` of the exponent; `th·Yl` is added to `fl` for the low part `Yl`, and `th + fl`, the only rounding that matters, is scaled by `2^ie`. The result is `C` below `2^-28`; `+0` from `38.5703125` on, where the density is below `2^-1074`.

## Tests

`tests/ext_npdf.c` compares the functions with MPFR at 320 bits (`tools/check_ext.py`).
