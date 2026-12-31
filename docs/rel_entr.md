# `mathri_rel_entrf_*` and `mathri_rel_entr_*`: `rel_entr(x, y) = x·log(x/y)`

The terms of the relative entropy of two distributions, for finite `x, y > 0`. The other inputs follow SciPy's
`rel_entr`: `x = ±0` with `y ≥ 0` gives `+0`, any other argument that is zero or negative gives `+∞`, and NaN gives NaN.
As with its formula, `x = +∞` gives `+∞`, `x > 0` with `y = +∞` gives `-∞`, and two infinities give NaN.

[`kl_div`](kl_div.md) is `rel_entr(x, y) - x + y`, and runs the same programs with another end.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rel_entrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rel_entrf.ryzen-9700x.svg" alt="rel_entrf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rel_entrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rel_entrf.apple-m4.svg" alt="rel_entrf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rel_entr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rel_entr.ryzen-9700x.svg" alt="rel_entr on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rel_entr"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rel_entr.apple-m4.svg" alt="rel_entr on Apple M4" width="49%"></a>
</p>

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
