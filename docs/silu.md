# `mathri_silu_*`: binary64 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0`, NaN gives NaN. No input overflows; the left tail underflows from `x ≈ -715`
down, to `-0` from `x ≈ -752` down.

`mathri_silu_p3` is within `2^3` ulp on every finite input, with no axiom (`Mathri.Special.Silu.F64.siluD_spec`).
There is no more accurate program: `mathri_silu_p0` … `p2` need `e^-x` beyond binary64, and `_cr` and
`_in` a search of the inputs hardest to round.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#silu"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/silu.ryzen-9700x.svg" alt="silu on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#silu"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/silu.apple-m4.svg" alt="silu on Apple M4" width="49%"></a>
</p>

## The program

`Mathri/Special/Silu/F64/P3/Fn.lean`, with `E(t) ≈ e^t` by `exp`'s table and polynomial of every mode
(`Mathri.Exp.expC`, within `5·2^-54` relatively for `|t| < 690`), with FMA or without:

    |x| ≤ 689:            x/(1 + E(-x))
    x > 689, ±0:          x
    -760 ≤ x < -689:      (x·E(x/2))·E(x/2)      ≈ x·e^x; only the last product can underflow
    x < -760:             -0

In units of `2^-54`, of which an ulp is at least 2, the first path loses 5 in `e^-x` and at most 9 in
the sum and the quotient; the tail loses 5 twice and 4 in the products. The underflow of the last
operation adds at most an ulp. The two ladders differ only in the exponential.

In RD, RU and RZ, `mathri_silu_p3` changes no rounding mode: it runs the FMA-free program in the caller's
mode (`Mathri.Special.Silu.F64.AnyMode.try_spec`), but for `-760 ≤ x < -689`, where the bound above
has no room for two products of a full ulp each, and for `±∞` and NaN. These run in
round-to-nearest.
