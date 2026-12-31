# `mathri_rel_entrf_*` and `mathri_rel_entr_*`: `rel_entr(x, y) = x·log(x/y)`

The terms of the relative entropy of two distributions, for finite `x, y > 0`. The other inputs follow SciPy's
`rel_entr`: `x = ±0` with `y ≥ 0` gives `+0`, any other argument that is zero or negative gives `+∞`, and NaN gives NaN.
As with its formula, `x = +∞` gives `+∞`, `x > 0` with `y = +∞` gives `-∞`, and two infinities give NaN.

[`kl_div`](kl_div.md) is `rel_entr(x, y) - x + y`, and runs the same programs with another end.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_rel_entrf_p0` | (0, π/2]² | 52.1 / 9.5<br>(57.7 / 10.1) | 135 / 134<br>(137 / 138) | 135 / 134<br>(137 / 138) | 135 / 134<br>(137 / 138) |
| | All (log-uniform) | 49.5 / 7.0<br>(54.7 / 7.4) | 134 / 133<br>(136 / 137) | 134 / 133<br>(136 / 137) | 134 / 133<br>(136 / 137) |
| `mathri_rel_entrf_p0_x4` | (0, π/2]² | 67.7 / 8.0<br>(74.6 / 8.6) | 151 / 39.0<br>(159 / 40.4) | 152 / 39.3<br>(159 / 40.5) | 152 / 38.8<br>(158 / 40.4) |
| | All (log-uniform) | 61.8 / 5.7<br>(69.0 / 6.4) | 146 / 36.9<br>(153 / 38.9) | 146 / 37.1<br>(153 / 38.9) | 145 / 37.5<br>(153 / 39.0) |
| `mathri_rel_entrf_p0_x8` | (0, π/2]² | 98.4 / 7.9<br>(112 / 9.6) | 196 / 23.0<br>(208 / 24.5) | 196 / 23.1<br>(207 / 24.6) | 196 / 23.1<br>(208 / 24.5) |
| | All (log-uniform) | 87.6 / 5.6<br>(93.5 / 6.3) | 184 / 21.5<br>(186 / 21.6) | 184 / 21.5<br>(185 / 21.7) | 182 / 21.5<br>(186 / 21.7) |
| `mathri_rel_entrf_p0_x16` | (0, π/2]² | 147 / 8.1<br>(157 / 9.0) | 258 / 15.6<br>(278 / 17.0) | 258 / 15.6<br>(279 / 16.9) | 257 / 15.5<br>(279 / 17.0) |
| | All (log-uniform) | 113 / 5.9<br>(121 / 6.4) | 224 / 13.5<br>(234 / 14.1) | 223 / 13.5<br>(234 / 14.1) | 224 / 13.4<br>(234 / 14.1) |
| `mathri_rel_entr_p0` | (0, π/2]² | 78.8 / 17.4<br>(101 / 34.4) | 166 / 167<br>(185 / 186) | 164 / 166<br>(184 / 187) | 163 / 166<br>(184 / 186) |
| | All (log-uniform) | 127 / 53.1<br>(146 / 66.0) | 211 / 210<br>(229 / 229) | 209 / 209<br>(229 / 229) | 209 / 208<br>(229 / 229) |
| `mathri_rel_entr_p0_x2` | (0, π/2]² | 87.7 / 14.9<br>(101 / 23.6) | 179 / 90.6<br>(184 / 94.5) | 176 / 89.0<br>(183 / 94.4) | 175 / 88.8<br>(184 / 94.4) |
| | All (log-uniform) | 193 / 60.4<br>(227 / 75.2) | 283 / 144<br>(317 / 162) | 281 / 143<br>(316 / 162) | 280 / 142<br>(316 / 162) |
| `mathri_rel_entr_p0_x4` | (0, π/2]² | 115 / 14.9<br>(139 / 23.2) | 208 / 51.3<br>(233 / 56.2) | 208 / 50.5<br>(233 / 56.1) | 207 / 50.0<br>(233 / 56.1) |
| | All (log-uniform) | 335 / 64.6<br>(404 / 80.8) | 428 / 106<br>(501 / 123) | 429 / 105<br>(504 / 122) | 429 / 105<br>(504 / 122) |
| `mathri_rel_entr_p0_x8` | (0, π/2]² | 142 / 13.9<br>(208 / 22.6) | 249 / 30.9<br>(316 / 38.7) | 249 / 30.4<br>(316 / 38.7) | 249 / 30.3<br>(317 / 38.7) |
| | All (log-uniform) | 593 / 68.8<br>(728 / 84.8) | 716 / 89.2<br>(852 / 106) | 716 / 88.9<br>(851 / 106) | 716 / 88.7<br>(852 / 106) |

## The binary32 program

`mathri_rel_entrf_p0` (`Mathri/Special/RelEntr/F32/Fn.lean`) is within an ulp on all finite `x, y > 0`, or an infinity
where a value within an ulp of the result is past the largest finite one. No axiom. It computes in binary64, where
every binary32 is normal and no quotient or product leaves the range, and rounds once. With `d = x - y`:

    16·|d| ≤ x    w = d/x,  d + (d·w)·q(w)        q(w) = (-log(1 - w) - w)/w², a polynomial
    otherwise     x·log(x/y)                      log: the main path of `mathri_log_p20`

* `log(x/y) = -log(1 - w)`, so the first line is `d + d·w/2 + …`, which keeps the leading term `d` whole: nothing
  cancels however near `x` and `y` are.
* Away from there `|log(x/y)| ≥ 1/17`, and an absolute error of the quotient's logarithm stays a relative one.

Outside round-to-nearest a program of the caller's mode runs, within an ulp too, with no change of the mode
(`Mathri/Special/RelEntr/F32/P0/Any.lean`): `x·log(x/y)` in binary64 in that mode for all arguments, rounded to
nearest on its words. The logarithm of the rounded quotient serves, as `|log(x/y)| ≥ 2^-25` for two different
binary32 numbers.

## The binary64 program

`mathri_rel_entr_p0` (`Mathri/Special/RelEntr/F64/Fn.lean`) has the same promise in binary64, with no axiom:

    32·|d| ≤ x    w = d/x, p = d·w:   d + p·(1/2 + w·q(w))
    otherwise     q = x/y, H + L = log q, P = x·H:
                  P + (e + x·L - r)               e: the error of P, r = q·y - x

* `d` is exact in the first line (Sterbenz). The terms after it are at most `|d|/60`, and their errors small beside the
  rounding of the sum.
* `H + L` is the logarithm of the first stage of the binary64 `log2_cr`, within `118·2^-69` relatively
  (`Mathri/Special/RelEntr/F64/LnAll.lean`). `x/y` is rounded, and `log(x/y) = log q - r/x + …`: the remainder `r`
  puts back what the quotient lost. `e` and `r` come from FMA or from Dekker's product.

This runs for `x` and `y` in `[2^-240, 2^240)`, where all products and remainders are exact or harmless. Other
arguments go to a cold function:

* `x/y` within `2^±60`: both arguments times one power of two, since `rel_entr(s·x, s·y) = s·rel_entr(x, y)`, and the
  same program; the result is scaled back (`Mathri/Special/F64/ScaleBack.lean`), once rounded in the subnormal range.
* otherwise each argument times a power of two of its own, and `log(x/y)` corrected by the multiple of `log 2`
  between them, as a pair.

## Proof

Each branch gives `RN(z)` with `z` within `3·2^-56` relatively of the function, which makes the result one of its two
neighbours (`Mathri.F64.faithful`), and keeps it so after the scaling back (`sback_spec`). The branches are
`Near.lean`, `Far.lean` and `Ext.lean` under `Mathri/Special/RelEntr/F64`; `Ker.lean` and `Spec.lean` join them.
`Mathri/Special/RelEntr/Real.lean` has the series and the size of the function.

There is no `_cr` and no `_in` in either format: pairs of arguments are too many to search for the hard cases.

## Tests

`tests/ext_rel_entr.c` compares with MPFR, in the four rounding modes, scalar and SPMD, on random pairs of every
magnitude, pairs with `x/y` from one bit off `1` to `2`, and pairs at the changes of method (`tools/check_ext.py`).
