# `mathri_rel_entrf_*` and `mathri_rel_entr_*`: `rel_entr(x, y) = x·log(x/y)`

The terms of the relative entropy of two distributions, for finite `x, y > 0`. The other inputs follow SciPy's
`rel_entr`: `x = ±0` with `y ≥ 0` gives `+0`, any other argument that is zero or negative gives `+∞`, and NaN gives NaN.
As with its formula, `x = +∞` gives `+∞`, `x > 0` with `y = +∞` gives `-∞`, and two infinities give NaN.

[`kl_div`](kl_div.md) is `rel_entr(x, y) - x + y`, and runs the same programs with another end.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_rel_entrf_p0` | (0, π/2]² | 51.8 / 9.4<br>(57.8 / 10.9) | 135 / 134<br>(138 / 138) | 134 / 134<br>(138 / 138) | 135 / 134<br>(138 / 138) |
| | All (log-uniform) | 49.2 / 7.0<br>(55.0 / 8.1) | 134 / 133<br>(137 / 137) | 134 / 133<br>(138 / 137) | 134 / 133<br>(137 / 137) |
| `mathri_rel_entrf_p0_x4` | (0, π/2]² | 68.1 / 8.2<br>(74.7 / 8.9) | 153 / 38.5<br>(161 / 40.4) | 153 / 38.5<br>(159 / 40.5) | 153 / 38.5<br>(161 / 40.5) |
| | All (log-uniform) | 61.8 / 5.8<br>(68.7 / 6.6) | 148 / 37.4<br>(155 / 39.3) | 146 / 37.1<br>(155 / 39.2) | 148 / 37.4<br>(153 / 39.2) |
| `mathri_rel_entrf_p0_x8` | (0, π/2]² | 104 / 8.0<br>(114 / 8.9) | 202 / 23.9<br>(207 / 24.5) | 201 / 23.8<br>(207 / 24.4) | 203 / 23.7<br>(208 / 24.4) |
| | All (log-uniform) | 92.2 / 5.8<br>(99.1 / 6.6) | 189 / 22.4<br>(195 / 22.8) | 188 / 22.4<br>(195 / 22.8) | 191 / 22.4<br>(195 / 22.8) |
| `mathri_rel_entrf_p0_x16` | (0, π/2]² | 144 / 8.3<br>(164 / 9.5) | 261 / 15.6<br>(281 / 16.9) | 261 / 15.6<br>(281 / 16.9) | 260 / 15.6<br>(279 / 16.9) |
| | All (log-uniform) | 112 / 5.8<br>(119 / 6.4) | 227 / 13.6<br>(242 / 14.4) | 228 / 13.6<br>(242 / 14.4) | 227 / 13.4<br>(243 / 14.5) |
| `mathri_rel_entr_p0` | (0, π/2]² | 78.9 / 18.1<br>(101 / 35.2) | 164 / 167<br>(187 / 189) | 168 / 170<br>(186 / 189) | 166 / 166<br>(186 / 189) |
| | All (log-uniform) | 126 / 56.9<br>(146 / 69.3) | 208 / 208<br>(232 / 232) | 210 / 210<br>(230 / 230) | 208 / 208<br>(230 / 230) |
| `mathri_rel_entr_p0_x2` | (0, π/2]² | 87.5 / 15.1<br>(101 / 23.6) | 175 / 88.2<br>(189 / 94.0) | 178 / 88.9<br>(187 / 93.9) | 175 / 88.1<br>(187 / 93.8) |
| | All (log-uniform) | 192 / 61.3<br>(227 / 75.8) | 281 / 140<br>(322 / 160) | 284 / 140<br>(319 / 158) | 280 / 140<br>(319 / 159) |
| `mathri_rel_entr_p0_x4` | (0, π/2]² | 116 / 15.8<br>(140 / 23.6) | 214 / 51.2<br>(234 / 57.5) | 214 / 51.9<br>(234 / 56.8) | 214 / 51.1<br>(234 / 56.9) |
| | All (log-uniform) | 321 / 64.8<br>(388 / 80.6) | 431 / 104<br>(500 / 123) | 431 / 105<br>(501 / 122) | 433 / 104<br>(501 / 122) |
| `mathri_rel_entr_p0_x8` | (0, π/2]² | 144 / 14.9<br>(209 / 22.8) | 266 / 32.1<br>(321 / 40.1) | 265 / 32.3<br>(322 / 39.7) | 266 / 32.1<br>(321 / 39.8) |
| | All (log-uniform) | 591 / 70.1<br>(721 / 85.3) | 718 / 89.5<br>(856 / 107) | 721 / 89.7<br>(855 / 107) | 720 / 89.5<br>(855 / 107) |

## The binary32 program

`mathri_rel_entrf_p0` (`Mathri/Special/RelEntr/F32/Fn.lean`) is within an ulp on all finite `x, y > 0`, or an infinity
where a value within an ulp of the result is past the largest finite one. No axiom. It computes in binary64, where
every binary32 is normal and no quotient or product leaves the range, and rounds once. With `d = x - y`:

    16·|d| ≤ x    w = d/x,  d + (d·w)·q(w)        q(w) = (-log(1 - w) - w)/w², a polynomial
    otherwise     x·log(x/y)                      log: the main path of `mathri_log_p20`

* `log(x/y) = -log(1 - w)`, so the first line is `d + d·w/2 + …`, which keeps the leading term `d` whole: nothing
  cancels however near `x` and `y` are.
* Away from there `|log(x/y)| ≥ 1/17`, and an absolute error of the quotient's logarithm stays a relative one.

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
