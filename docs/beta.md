# `mathri_betaf_*`: the beta function, `beta(a, b) = Γ(a)Γ(b)/Γ(a + b)`

For finite positive `a` and `b`. At the ends the limits: a zero of either sign gives `+∞` with a zero or a finite
positive argument, `+∞` gives `+0` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN
give NaN. The result is `+∞` only where a value within the stated ulps of `B(a, b)` is beyond the largest finite
binary32 (`Close32`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_beta` | (0, π/2]² | 264 / 155 | 262 / 154 | 263 / 154 | 263 / 154 |
| | All (log-uniform) | 247 / 153 | 245 / 147 | 250 / 164 | 246 / 150 |
| Cephes `betaf` | (0, π/2]² | 112 / 95.7 | 113 / 94.1 | 112 / 93.0 | 113 / 92.9 |
| | All (log-uniform) | 219 / 128 | 219 / 129 | 194 / 128 | 172 / 119 |
| pxfm `f_betaf` | (0, π/2]² | 119 / 68.3 | 119 / 68.3 | 119 / 68.3 | 119 / 68.5 |
| | All (log-uniform) | 111 / 60.7 | 111 / 60.8 | 111 / 60.7 | 111 / 60.7 |
| `mathri_betaf_p0` | (0, π/2]² | 331 / 247<br>(331 / 247) | 426 / 427<br>(425 / 426) | 426 / 427<br>(425 / 427) | 426 / 428<br>(426 / 428) |
| | All (log-uniform) | 162 / 106<br>(160 / 105) | 258 / 258<br>(257 / 257) | 258 / 258<br>(258 / 258) | 257 / 257<br>(257 / 258) |
| `mathri_betaf_p0_x4` | (0, π/2]² | 649 / 150<br>(649 / 150) | 747 / 188<br>(746 / 187) | 747 / 188<br>(747 / 188) | 747 / 188<br>(746 / 188) |
| | All (log-uniform) | 710 / 163<br>(709 / 164) | 806 / 203<br>(804 / 202) | 807 / 203<br>(804 / 202) | 807 / 203<br>(804 / 202) |
| `mathri_betaf_p0_x8` | (0, π/2]² | 1106 / 131<br>(1119 / 133) | 1205 / 149<br>(1217 / 151) | 1206 / 149<br>(1217 / 151) | 1207 / 150<br>(1216 / 151) |
| | All (log-uniform) | 1518 / 183<br>(1562 / 189) | 1636 / 204<br>(1665 / 208) | 1635 / 203<br>(1667 / 208) | 1634 / 203<br>(1666 / 208) |
| `mathri_betaf_p0_x16` | (0, π/2]² | 2220 / 138<br>(2217 / 137) | 2350 / 147<br>(2349 / 146) | 2352 / 147<br>(2348 / 146) | 2350 / 146<br>(2350 / 146) |
| | All (log-uniform) | 3851 / 239<br>(3831 / 238) | 3966 / 248<br>(3990 / 249) | 3975 / 248<br>(3992 / 249) | 3975 / 248<br>(3987 / 248) |

## The binary32 program

`mathri_betaf_p0` (`Mathri/Special/Beta/F32/Fn.lean`) is within an ulp for all finite positive `a` and `b`, with no axiom
(`Mathri.Special.Beta.F32.btfFn_spec`). With `h ≥ l` the two arguments in binary64, `s = RN(h + l)` and
`c(y) = (1/12 - 1/(360·y²))/y`:

    h < 80       round((tgamma(h)/tgamma(s))·tgamma(l))
    l < 80       round(tgamma(l)·exp(-L)),  L = ((h - 1/2)·log1p(l/h) + (l·log(s) - l)) + (c(s) - c(h))
    otherwise    +0

* `tgamma`, `exp`, `log` and `log1p` are the bodies of the `_p0` programs of binary64 (with FMA, or their FMA-free variants), called as C functions of
  their own.
* Below 80 the rounding of `h + l` moves `log Γ` by at most `2^-38` (`Mathri.Special.Beta.lG_near`, from its convexity), and
  the product is within `2^-33` relatively. The quotient comes first: it is at most 4, so nothing overflows in
  binary64, though each `Γ` can be `2^149` and more.
* From 80 on `L` is the difference of Stirling's series at `h + l` and `h`, in the form that does not cancel, with two
  corrections; what they leave out is below `2^-38` (`Mathri.Special.Beta.beta_stir`). `L` is at most about 7300, and the
  program's within `2^-33` absolutely, over the whole range of `h`.
* With both arguments from 80 on `B(a, b) ≤ B(80, 80) < 2^-151`, less than half the least binary32
  (`Mathri.Special.Beta.beta_small`).
* The one rounding to binary32 gives one of the two neighbours, subnormal results and `+∞` included
  (`Mathri.F64.rnd_close`).

With FMA and without, the program is the same but for the functions it calls.

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. The binary64 `beta`
([beta64.md](beta64.md)) is another program: this scheme loses the bits that the sum `a + b` and the exponent `L` cost, so
it has them as pairs. The logarithm of `beta` is `lbeta` ([lbeta.md](lbeta.md)).

## Tests

`tests/ext_beta.c` compares with MPFR in the four rounding modes, on random pairs of every magnitude and around the
threshold 80, and the SPMD version of 8 lanes with the scalar one.
