# `mathri_rgammaf_*` and `mathri_rgamma_*`: the reciprocal gamma function, `rgamma(x) = 1/Γ(x)`

Entire: `0` at `0` and the negative integers, the poles of `Γ`. `±0` give `±0`, the negative integers and `+∞` give
`+0`, `-∞` and NaN give NaN. Between the negative integers `1/Γ` leaves the finite range from `x ≈ -33.4` (binary32),
`≈ -169.5` (binary64) down: there the result is `±∞`, of the sign of `1/Γ(x)`, only where a value within the stated ulps
is beyond the largest finite one (`Close32`, `Close64`, as for `rootn` and `tgamma`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rgamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rgamma.ryzen-9700x.svg" alt="rgamma on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rgamma"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rgamma.apple-m4.svg" alt="rgamma on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rgammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rgammaf.ryzen-9700x.svg" alt="rgammaf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rgammaf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rgammaf.apple-m4.svg" alt="rgammaf on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_rgammaf_p0` ([`Gen.lean`](../Mathri/Special/Rgamma/F32/P0/Gen.lean)) is within an ulp on every finite input in
every rounding mode, with no axiom (`Mathri.Special.Rgamma.F32.P0.Gen.anyFn_spec`). It computes in binary64 in the
caller's mode and rounds to nearest on the words of the result; it has no FMA and serves every target. With `y` the
binary64 kernel of the FMA-free `mathri_tgammaf_p0` ([tgamma.md](tgamma.md)), within `2^-26` of `Γ`, the result is
`1/(y·p)`:

* from `0x1.18522p5` to `44`, `y` is the kernel at `x - 9` and `p = (x - 1)…(x - 9)`; else `p = 1`;
* for `|x| < 2^-40` the result is `x`, and from `44` on `+0`;
* the negative integers give `+0`.

## The binary64 program

`mathri_rgamma_p2` (`Mathri/Special/Rgamma/F64/Fn.lean`) is within 4 ulp on every finite input, with no axiom
(`Mathri.Special.Rgamma.F64.rgdFn_spec`), on the same `tgamma`; `y = tgamma(x)`, or `tgamma(x + 1)` for `-256 ≤ x < -128`:

    y NaN              +0, a negative integer
    x < -256           ±∞
    -256 ≤ x < -128    16·((x/16)/y), or ±∞ where |y| < 2^-1018 or |(x/16)/y| ≥ 2^1020
    y = ±∞             x for |x| < 1/4
                       (1/tgamma(x - 8))/((x - 1)(x - 2)…(x - 8)) for x < 179
                       +0 beyond
    otherwise          1/y

* The ulp of `tgamma` is worth up to two ulps of `1/y`, and the rounding of the quotient up to one: the theorem is
  within 4 ulp, no public name `_p0` or `_p1` exists (`Fam.minP`). They need `Γ` as a pair before its last rounding.
* On the left `1/Γ(x) = x/Γ(x + 1)` keeps the divisor a normal number wherever the result is finite.
* On the right `Γ(x)` overflows before `1/Γ(x)` underflows: there the results are subnormal, and eight exact factors
  bring the argument back.

With FMA and without, both programs are the same but for the `tgamma` they call. There is no `_cr` and no `_in` in either format: they need a
search of the hardest cases, which has not been made.

Outside round-to-nearest, `_p2` first takes, in the caller's mode, the reciprocal of the double-double of the quick kernel of [`tgamma`](tgamma.md#the-quick-kernel) on `-1.59 < x < 2.4`, with `x` itself below 2<sup>-60</sup> and `+0` from 256 on; other `x` go behind the mode switch ([`Any.lean`](../Mathri/Special/Rgamma/F64/P2/Any.lean)).

## Tests

`tests/ext_rgamma.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, around the thresholds and next to the negative integers (`tools/check_ext.py`).
