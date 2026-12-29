# `mathri_sincosf_*` and `mathri_sincos_*`: `sin(x)` and `cos(x)` at once

    mathri_f64_sincos r = mathri_sincos_p0(x);      /* r.sin, r.cos */

The result is a struct, `mathri_f32_sincos` or `mathri_f64_sincos` with the members `sin` and `cos`, returned in registers;
the SPMD versions return one of two vectors (`mathri_f64x4_sincos`). Each member keeps the promise of the function alone:
[`sin`](sin.md), [`cos`](cos.md), [`sinf`](sinf.md), [`cosf`](cosf.md). `±0` give `(±0, 1)`; `±∞` and NaN give NaN in both.

## Timings

Not measured yet.

## The binary64 program

`mathri_sincos_p0` (`Mathri/Special/Sincos/F64`) is within an ulp in both results on every finite input, with no axiom. For
`2^-26 ≤ |x| < 2^20` (`2^11` without FMA) it is `mathri_sin_p0` up to its last sum: one reduction `x = kπ/128 + r`, one row
`(s, c) = (sin, cos)(kπ/128)` of the table in double-double, one polynomial for `sin r - r` and one for `cos r - 1`. Then

    sin x = s + (c·r + small terms)
    cos x = c + (-s·r + small terms)

The second is the first a quarter turn on, where `(s, c)` becomes `(c, -s)`, and so is its proof
(`Mathri.Special.Sincos.row_turn`): the theorem on a row says nothing of which row it is. Any other input goes to the whole
programs behind `mathri_sin_p0` and `mathri_cos_p0`, one after the other.

## The binary32 program

`mathri_sincosf_p0` (`Mathri/Special/Sincos/F32`) is within an ulp in both, with no axiom. For `2^-12 ≤ |x| < 2^20` it makes
the reduction of `mathri_sinf_p0` once, in binary64, and sums its cubic on two rows of the table: `j` for the sine and
`j + 32` modulo 128, a quarter turn on, for the cosine. Any other input goes to the programs that `mathri_sinf_p0` and
`mathri_cosf_p0` run there.

There is no `_cr` and no `_in`: call the functions one by one.

## Tests

`tests/ext_sincos.c` compares both results with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).
