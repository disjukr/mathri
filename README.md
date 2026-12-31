# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. What a terrible pun---sorry.

## Usage

```c
#include "mathri.h"

        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//                    |    +------ Logarithmic precision, ±2^3 ulps
//    Function name --+
//                    |    +------ Correctly rounded
//                    |    |  +--- Lane count, if vectorized
//                   _|__ _| _|_
mathri_f32x16 mathri_sinf_cr_x16(mathri_f32x16 x);
```

Naming rules:

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is the ISO C name where there is one, and otherwise the usual one (of C++17, SciPy or Cephes). For example, `sin` is a sine function for binary64 and `sinf` is one for binary32.
* The precision suffix follows: `_cr` (correctly rounded), `_in` (interval variant) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Each function can be described with a long ladder with increasingly inaccurate programs in-between. The correctly rounded `_cr` is at the bottom, `_p0` is one step higher (conventionally reserved for faithful rounding), and `_p1`, `_p2` and so on are placed increasingly higher, up to 22 (binary32) or 51 (binary64) because no bits would be correct beyond that. Each step pointed by `_pN` is dense and runs the most inaccurate program at that step or lower; if there are only `_p0`, `_p7` and `_p20` programs, `_p1` through `_p6` would be same as `_p0` and `_p8` through `_p19` would be same as `_p7` and so on. This allows for the ABI stability because any update to programs and ladder is completely hidden from the public interface. `abi/exports.txt` and, for the special functions, `abi/exports_special.txt` list every public name; the printers fail if one would disappear.

Interval variants, `_in`, are out of ladders and compute useful bounds `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`. Bounds are represented by the structure `mathri_<valuetype>_in` with two fields `lo` and `hi` of that value type. Any resulting bounds are guaranteed to be at most 1 ulp wide if finite, and are either [max finite, +∞], [+∞, +∞], [-∞, min finite], [-∞, -∞] or [NaN, NaN] if non-finite. For finite results, it can be thought that they essentially compute the two directed roundings of the exact result at once. Exact values `v` give tight bounds `[v, v]`.

All functions keep their contracts in any standard IEEE 754 rounding mode: round-to-nearest-even (RN), round-down (RD), round-up (RU) and round-to-zero (RZ). In particular `_cr` always returns *the* exact result rounded accordingly. The scalar correctly rounded functions (`_cr`) raise the exceptions ISO C Annex F requires, but may also raise inexact or underflow when not required; the flags of `_pN`, `_in` and the vectorized functions are unspecified. In absolutely no circumstances `errno` is set. There is also absolutely no guarantee about the choice of implementations---for example, vectorized implementations sometimes differ from their scalar counterparts (typically for performance). FMA (fused multiply-add) is recommended but not required; any function requiring FMA has an FMA-free alternative path.

When `MATHRI_IMPLS` is set to 1 (typically for tests), `mathri.h` also declares every internal implementation function as `mathri_impl_<func>_<prec>` and also two tables `mathri_impls` and `mathri_exports`. They can be used to enumerate all available implementations for given function.

## Functions

`mathri.h` declares the functions in this table. The [special](#special-functions) and [complex functions](#complex-functions) have headers of their own.

| Function | Best libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 58.0ᵖ / 14.8ᵖ | 48.3 / 15.1 | 44.0 / 9.7 | 92.7 / 35.8 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L48) |
| **[`acosf`](docs/atanf.md)** | 41.6ᶜ / 16.9ᶜ | 45.0 / 7.0 | 40.8 / 6.1 | 59.2 / 9.7 | ([`acosf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L169)) |
| **[`acosh`](docs/asinh.md)** | 68.3ᵖ / 14.3ᵖ | 64.5 / 15.3 | 63.1 / 12.4 | 68.4 / 16.0 | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L39) |
| **[`acoshf`](docs/asinhf.md)** | 43.7ᵃ / 6.2ᵃ | 36.2 / 5.0 | 36.2 / 5.0 | 51.0 / 7.5 | ([`acoshf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L384)) |
| **[`acospi`](docs/acospi.md)** | 62.0ᵖ / 16.2ᵖ | 56.4 / 21.9 | 64.0 / 16.2 | 61.2 / 22.5 | [`acospi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L78), [`acospi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L68) |
| **[`acospif`](docs/acospif.md)** | 40.6ᶜ / 7.8ᶜ | 45.5 / 6.8 | 45.5 / 6.8 | 59.2 / 10.4 | ([`acospif_cell`](Mathri/Atanpi/F32/CR/AcosTMD.lean#L127)) |
| **[`asin`](docs/atan.md)** | 61.7ᵖ / 12.9ᵖ | 50.3 / 16.5 | 44.5 / 9.6 | 93.3 / 34.2 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L45) |
| **[`asinf`](docs/atanf.md)** | 40.9ᶜ / 16.4ᶜ | 45.9 / 6.6 | 38.8 / 5.1 | 60.3 / 9.5 | ([`asinf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L111)) |
| **[`asinh`](docs/asinh.md)** | 69.3ᵖ / 16.9ᵖ | 66.2 / 14.6 | 63.9 / 11.3 | 68.3 / 15.9 | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L40) |
| **[`asinhf`](docs/asinhf.md)** | 48.2ᵃ / 11.0ᵃ | 41.5 / 7.1 | 64.4 / 7.1 | 54.5 / 9.1 | ([`asinhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L222)) |
| **[`asinpi`](docs/asinpi.md)** | 64.8ᵖ / 15.6ᵖ | 57.6 / 20.7 | 64.1 / 13.8 | 61.7 / 21.6 | [`asinpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L75), [`asinpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L63) |
| **[`asinpif`](docs/asinpif.md)** | 40.5ᶜ / 7.8ᶜ | 46.7 / 6.6 | 46.7 / 6.6 | 60.0 / 9.4 | ([`asinpif_cell`](Mathri/Atanpi/F32/CR/AsinTMD.lean#L282)) |
| **[`atan`](docs/atan.md)** | 60.4ᵖ / 10.3ᵖ | 55.5 / 9.2 | 44.1 / 9.6 | 61.8 / 15.0 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L42) |
| **[`atan2`](docs/atan2.md)** | 68.7ᵖ / 17.1ᵖ | 70.5 / 18.8 | 67.4 / 10.5 | 77.1 / 25.2 | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L43) |
| **[`atan2f`](docs/atan2f.md)** | 58.2ᴹ / 8.7ᵖ | 53.8 / 8.0 | 49.1 / 8.0 | 69.4 / 11.7 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40) |
| **[`atan2pi`](docs/atan2pi.md)** | 71.9ᵖ / 18.7ᵖ | 73.0 / 20.8 | 69.4 / 10.8 | 78.9 / 26.3 | [`atan2pi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L82), [`atan2pi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L73) |
| **[`atan2pif`](docs/atan2pif.md)** | 57.5ᴹ / 8.8ᵖ | 53.8 / 8.1 | 49.1 / 7.3 | 82.1 / 25.4 | ([`atan2pif_tmd`](Mathri/Atanpi/F32/CR/Atan2TMD.lean#L47)) |
| **[`atanf`](docs/atanf.md)** | 48.1ᵃ / 6.0ᵖ | 50.1 / 6.8 | 38.7 / 5.5 | 84.1 / 8.7 | ([`atanf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L76)) |
| **[`atanh`](docs/asinh.md)** | 69.3ᵖ / 17.6ᵖ | 54.7 / 13.5 | 53.5 / 10.5 | 58.9 / 14.3 | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L44) |
| **[`atanhf`](docs/asinhf.md)** | 47.1ᶜ / 9.1ᵖ | 50.5 / 6.6 | 50.5 / 6.6 | 66.9 / 9.8 | ([`atanhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L415)) |
| **[`atanpi`](docs/atanpi.md)** | 64.4ᵖ / 11.6ᵖ | 55.9 / 10.3 | 54.1 / 7.1 | 61.3 / 14.8 | [`atanpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L72), [`atanpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L58) |
| **[`atanpif`](docs/atanpif.md)** | 49.7ᵖ / 6.0ᵖ | 50.2 / 6.8 | 50.2 / 6.8 | 69.1 / 9.9 | ([`atanpif_cell`](Mathri/Atanpi/F32/CR/TMD.lean#L193)) |
| **[`cbrt`](docs/cbrt.md)** | 49.6ᵃ / 6.1ᵃ | 42.3 / 8.3 | 40.0 / 6.4 | 44.8 / 11.3 | — |
| **[`cbrtf`](docs/cbrtf.md)** | 40.7ᶜ / 6.1ᵐ | 41.0 / 6.0 | 41.0 / 6.0 | 43.8 / 8.1 | — |
| **[`compoundn`](docs/compoundn.md)** | — | 62.8 / 21.9 | 49.8 / 17.2 | 71.8 / 23.8 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84), [`pow_in_tmd`](Mathri/Pow/F64/IN/TMD.lean#L49),<br>[`compoundn_over_tmd`](Mathri/Compoundn/F64/CR/TMD.lean#L33)<br>(`1 + x` exact, `n` in [-180,13113]) |
| **[`compoundnf`](docs/compoundn.md)** | — | 37.8 / 16.3 | 38.3 / 11.3 | 45.8 / 17.5 | — |
| **[`cos`](docs/cos.md)** | 61.0ᶜᵖ / 13.0ᶜ | 47.3 / 10.0 | 39.0 / 6.2 | 63.6 / 11.6 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L43) |
| **[`cosf`](docs/cosf.md)** | 42.2ᶜ / 10.0ᶜ | 36.5 / 5.5 | 34.5 / 4.0 | 68.1 / 10.5 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343)) |
| **[`cosh`](docs/sinh.md)** | 54.4ᵖ / 14.5ᵃ | 40.7 / 8.7 | 47.3 / 7.0 | 52.0 / 11.9 | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L40) |
| **[`coshf`](docs/sinhf.md)** | 37.5ᵃ / 7.5ᵃ | 33.1 / 5.2 | 31.1 / 4.2 | 61.5 / 8.4 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L96), [`coshf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L115)) |
| **[`cospi`](docs/pi.md)** | 47.0ᵃ / 10.9ᵖ | 43.2 / 8.3 | 42.3 / 6.5 | 50.1 / 13.2 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`cospif`](docs/pif.md)** | 41.1ᶜ / 6.1ᶜ | 35.0 / 5.0 | 30.8 / 4.0 | 67.2 / 9.6 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L120), [`cospif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L596)) |
| **[`erf`](docs/erf.md)** | 71.2ᵍ / 18.4ᶜ | 46.6 / 11.8 | 44.1 / 7.3 | 52.4 / 14.3 | [`erf_tmd`](Mathri/Erf/F64/CR/TMD.lean#L47) |
| **[`erfc`](docs/erfc.md)** | 72.8ᵍ / 31.4ᵖ | 45.4 / 13.5 | 41.7 / 8.0 | 52.2 / 17.6 | [`erfc_tmd`](Mathri/Erfc/F64/CR/TMD.lean#L52) |
| **[`erfcf`](docs/erfcf.md)** | 63.7ᴹ / 12.8ᵖ | 36.2 / 5.0 | 36.2 / 5.0 | 50.3 / 7.0 | ([`erfcf_cell`](Mathri/Erfc/F32/CR/TMD.lean#L85)) |
| **[`erff`](docs/erff.md)** | 49.0ᵖ / 5.0ᵖ | 36.2 / 5.0 | 36.2 / 5.0 | 51.2 / 7.0 | ([`erff_cell`](Mathri/Erf/F32/CR/TMD.lean#L52)) |
| **[`exp`](docs/exp.md)** | 35.1ᵍ / 5.5ᵍ | 31.0 / 7.0 | 29.1 / 5.0 | 48.4 / 9.7 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L42) |
| **[`exp10`](docs/exp10.md)** | 36.1ᵍ / 5.3ᵍ | 32.6 / 7.3 | 32.9 / 5.0 | 48.8 / 10.0 | [`exp10_tmd`](Mathri/Exp10/F64/CR/TMD.lean#L46) |
| **[`exp10f`](docs/exp10f.md)** | 37.7ᵍ / 4.0ᵃ | 33.6 / 5.1 | 36.5 / 5.0 | 55.1 / 7.3 | [`exp10f_cell`](Mathri/Exp10/F32/CR/TMD.lean#L103) |
| **[`exp10m1`](docs/exp10m1.md)** | 53.7ᵖ / 10.8ᵖ | 46.8 / 11.0 | 41.4 / 6.4 | 53.6 / 12.6 | [`exp10m1_tmd`](Mathri/Exp10m1/F64/CR/TMD.lean#L45) |
| **[`exp10m1f`](docs/exp10m1f.md)** | 39.4ᴹᵖ / 8.1ᴹ | 35.8 / 5.6 | 38.5 / 5.0 | 53.4 / 7.3 | [`exp10m1f_cell`](Mathri/Exp10m1/F32/CR/TMD.lean#L78) |
| **[`exp2`](docs/exp2.md)** | 31.8ᵐ / 5.0ᵍᵐ | 29.2 / 6.8 | 28.3 / 5.0 | 35.2 / 8.5 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L42) |
| **[`exp2f`](docs/exp2f.md)** | 30.5ᶜ / 4.0ᵃᵍᵐ | 33.4 / 5.1 | 34.2 / 5.0 | 50.6 / 9.0 | ([`exp2f_cell`](Mathri/Exp2/F32/CR/TMD.lean#L87)) |
| **[`exp2m1`](docs/exp2m1.md)** | 55.5ᵖ / 11.8ᵖ | 49.6 / 14.2 | 41.1 / 6.4 | 57.1 / 15.6 | [`exp2m1_tmd`](Mathri/Exp2m1/F64/CR/TMD.lean#L46) |
| **[`exp2m1f`](docs/exp2m1f.md)** | 36.2ᵖ / 6.5ᵖ | 34.6 / 5.2 | 37.8 / 5.0 | 52.4 / 7.3 | [`exp2m1f_cell`](Mathri/Exp2m1/F32/CR/TMD.lean#L223) |
| **[`expf`](docs/expf.md)** | 34.7ᵃ / 4.0ᵃ | 34.5 / 5.0 | 36.5 / 5.0 | 55.4 / 9.0 | ([`expf_cell`](Mathri/Exp/F32/CR/TMD.lean#L127)) |
| **[`expm1`](docs/expm1.md)** | 51.8ˢ / 13.7ᵖ | 34.8 / 8.0 | 41.8 / 6.2 | 55.3 / 14.3 | [`expm1_tmd`](Mathri/Expm1/F64/CR/TMD.lean#L45) |
| **[`expm1f`](docs/expm1f.md)** | 39.8ᴹ / 8.0ᵖ | 35.1 / 5.1 | 38.6 / 5.0 | 53.3 / 7.3 | [`expm1f_cell`](Mathri/Expm1/F32/CR/TMD.lean#L145) |
| **[`hypot`](docs/hypot.md)** | 43.3ᵃ / 4.7ᵃ | 36.0 / 8.1 | 30.8 / 5.1 | 42.4 / 9.8 | — |
| **[`hypotf`](docs/hypotf.md)** | 28.0ᵍ / 3.0ᵃ | 28.0 / 4.0 | 28.0 / 4.0 | 50.7 / 8.0 | — |
| **[`lgamma`](docs/lgamma.md)** | 126ᵍ / 52.5ᶜ | 84.2 / 32.2 | 78.8 / 28.2 | 86.8 / 35.6 | [`lgamma_tmd`](Mathri/Lgamma/F64/CR/TMD.lean#L57) |
| **[`lgammaf`](docs/lgamma.md)** | 81.2ᴹ / 32.9ᴹ | 56.1 / 11.1 | 56.1 / 11.1 | 70.5 / 14.9 | ([`lgammaf_cell`](Mathri/Lgamma/F32/CR/TMD.lean#L1057)) |
| **[`log`](docs/log.md)** | 41.9ᵖ / 7.6ᵖ | 40.3 / 8.2 | 39.8 / 6.5 | 47.4 / 9.7 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L39) |
| **[`log10`](docs/log10.md)** | 45.7ᵖ / 8.7ᵖ | 42.7 / 8.7 | 41.7 / 7.0 | 48.9 / 10.3 | [`log10_tmd`](Mathri/Log10/F64/CR/TMD.lean#L51) |
| **[`log10f`](docs/log10f.md)** | 36.0ᶜ / 5.0ᵃ | 33.4 / 5.1 | 33.4 / 5.1 | 53.5 / 7.6 | [`log10f_cell`](Mathri/Log10/F32/CR/TMD.lean#L146) |
| **[`log10p1`](docs/log10p1.md)** | 60.2ᵖ / 17.6ᵖ | 49.0 / 11.8 | 48.0 / 9.2 | 52.5 / 13.2 | [`log10p1_tmd`](Mathri/Log10p1/F64/CR/TMD.lean#L55) |
| **[`log10p1f`](docs/log10p1f.md)** | 40.5ᶜ / 7.2ᵖ | 40.5 / 5.5 | 40.5 / 5.5 | 59.1 / 8.3 | [`log10p1f_cell`](Mathri/Log10p1/F32/CR/TMD.lean#L461) |
| **[`log1p`/`logp1`](docs/log1p.md)** | 52.8ˢ / 13.3ᶜ | 43.4 / 10.7 | 43.1 / 8.5 | 50.9 / 12.3 | [`log1p_tmd`](Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](Mathri/Log1p/F64/CR/TMD.lean#L59) |
| **[`log1pf`/`logp1f`](docs/log1pf.md)** | 40.9ᵃ / 7.0ᵃ | 40.3 / 5.4 | 40.3 / 5.4 | 59.5 / 9.3 | [`log1pf_cell`](Mathri/Log1p/F32/CR/TMD.lean#L253) |
| **[`log2`](docs/log2.md)** | 43.6ᵖ / 7.3ᵖ | 42.8 / 8.7 | 41.8 / 7.0 | 49.0 / 10.2 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L40) |
| **[`log2f`](docs/log2f.md)** | 34.7ᶜ / 5.0ᵃᵐᵖ | 33.8 / 5.0 | 33.8 / 5.0 | 53.2 / 7.3 | ([`log2f_cell`](Mathri/Log2/F32/CR/CellPoly/TMD.lean#L255)) |
| **[`log2p1`](docs/log2p1.md)** | 59.8ᵖ / 18.6ᵖ | 49.2 / 11.8 | 48.1 / 9.1 | 52.1 / 12.9 | [`log2p1_tmd`](Mathri/Log2p1/F64/CR/TMD.lean#L44) |
| **[`log2p1f`](docs/log2p1f.md)** | 40.4ᶜ / 7.2ᵖ | 40.2 / 5.2 | 40.2 / 5.2 | 59.4 / 7.9 | [`log2p1f_cell`](Mathri/Log2p1/F32/CR/TMD.lean#L687) |
| **[`logf`](docs/logf.md)** | 34.8ᵃ / 5.0ᵐ | 33.8 / 5.0 | 33.8 / 5.0 | 53.5 / 7.4 | ([`logf_cell`](Mathri/Log/F32/CR/CellPoly/TMD.lean#L144)) |
| **[`pow`](docs/pow.md)** | 79.8ᵍ / 14.8ᵍ | 63.9 / 15.3 | 66.5 / 13.7 | 70.8 / 18.5 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`y` in [-180,13113] ∩ ℤ),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`y`\| > 2^53) |
| **[`powf`](docs/powf.md)** | 65.5ᵍ / 8.9ᵃ | 71.8 / 11.1 | 73.9 / 9.4 | 75.3 / 12.3 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`pown`](docs/pow.md)** | 23.8ˢ / 27.2ˢ | 42.6 / 16.5 | 66.6 / 13.6 | 57.4 / 19.8 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`n` in [-180,13113]),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`n`\| > 2^53) |
| **[`powr`](docs/pow.md)** | — | 63.9 / 15.2 | 66.5 / 13.6 | 70.8 / 18.5 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`y` in [-180,13113] ∩ ℤ),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`y`\| > 2^53) |
| **[`pownf`](docs/powf.md)** | 63.6ᵏ / 30.8ᵏ | 73.2 / 10.6 | 72.7 / 9.1 | 47.8 / 14.3 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L84) |
| **[`powrf`](docs/powf.md)** | — | 70.3 / 10.4 | 70.2 / 8.6 | 75.3 / 12.2 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`rootn`](docs/rootn.md)** | — | 68.9 / 17.1 | 66.9 / 13.1 | 72.0 / 20.8 | — (`n` in [-4,4]) |
| **[`rootnf`](docs/rootn.md)** | — | 65.1 / 11.1 | 64.8 / 9.0 | 66.9 / 14.3 | [`rootnf_tmd`](Mathri/Rootn/F32/CR/TMD.lean#L43), [`rootnf_in_tmd`](Mathri/Rootn/F32/IN/TMD.lean#L41) |
| **[`rsqrt`](docs/rsqrt.md)** | 38.0ᶜ / 5.1ᶜ | 32.5 / 4.8 | 32.5 / 4.8 | 61.0 / 7.6 | — |
| **[`rsqrtf`](docs/rsqrtf.md)** | 29.0ᴹ / 4.0ᴸ | 29.0 / 4.0 | 29.0 / 4.0 | 31.4 / 6.0 | — |
| **[`sin`](docs/sin.md)** | 60.9ᶜ / 12.8ᶜ | 44.0 / 9.9 | 38.1 / 6.0 | 60.5 / 11.3 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L43) |
| **[`sinf`](docs/sinf.md)** | 42.4ᶜ / 7.4ᶜ | 36.5 / 5.5 | 34.6 / 4.0 | 66.9 / 10.3 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320)) |
| **[`sinh`](docs/sinh.md)** | 57.9ᵃᵖ / 14.8ᵃ | 43.8 / 11.1 | 47.8 / 8.4 | 59.7 / 18.4 | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L40) |
| **[`sinhf`](docs/sinhf.md)** | 40.7ᵃ / 9.3ᴸ | 33.1 / 5.2 | 33.1 / 5.2 | 61.3 / 8.3 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L91), [`sinhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L78)) |
| **[`sinpi`](docs/pi.md)** | 46.3ᵃ / 11.0ᵖ | 40.1 / 8.1 | 38.8 / 6.2 | 47.2 / 13.6 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`sinpif`](docs/pif.md)** | 42.0ᵖ / 7.0ᵖ | 34.8 / 5.0 | 30.7 / 4.0 | 52.9 / 8.3 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L115), [`sinpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L592)) |
| **[`tan`](docs/tan.md)** | 66.6ᵖ / 13.4ᵖ | 54.9 / 17.5 | 53.8 / 14.0 | 61.3 / 17.6 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L55) |
| **[`tanf`](docs/tanf.md)** | 48.1ᵖ / 7.0ᵖ | 44.3 / 5.5 | 44.3 / 5.5 | 78.8 / 12.7 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L128), [`tanf_cell`](Mathri/Tan/F32/CR/CellPoly/TMD.lean#L473)) |
| **[`tanh`](docs/sinh.md)** | 55.8ᵃ / 12.6ᵃ | 60.6 / 11.7 | 58.3 / 7.6 | 73.4 / 15.8 | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L44) |
| **[`tanhf`](docs/sinhf.md)** | 40.7ᶜ / 6.2ᵖ | 40.2 / 5.7 | 40.2 / 5.7 | 95.2 / 13.6 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L101), [`tanhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L148)) |
| **[`tanpi`](docs/pi.md)** | 55.3ᵃ / 13.2ᵖ | 50.7 / 14.6 | 49.2 / 12.1 | 63.6 / 20.9 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`tanpif`](docs/pif.md)** | 42.9ᶜ / 8.0ᵖ | 42.3 / 5.1 | 39.7 / 5.0 | 60.9 / 9.2 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L125), [`tanpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L600)) |
| **[`tgamma`](docs/tgamma.md)** | 74.5ᵏ / 46.2ᵖ | 69.8 / 19.9 | 63.6 / 15.2 | 72.0 / 21.8 | [`tgamma_tmd`](Mathri/Tgamma/F64/CR/TMD.lean#L56) |
| **[`tgammaf`](docs/tgamma.md)** | 62.7ᶜ / 32.3ᵖ | 43.6 / 8.8 | 43.6 / 8.8 | 135 / 48.2 | ([`tgammaf_cell`](Mathri/Tgamma/F32/CR/TMD.lean#L191)) |

(More detailed timing informations are available from a separate website: <https://lifthrasiir.github.io/mathri/speed/>)

Here each timing reads **latency / (reciprocal) throughput** in core cycles of an Apple M4: latency per call with each input depending on the previous result, throughput per element. The inputs are typical ones (e.g. `|y| ≤ 4` for the powers); [docs/timings.md](docs/timings.md) says how and on what they were measured, with the versions of the libraries. **Best libm** is the best of nine libraries, for latency and for throughput separately, each marked by the library it comes from: ᵃ Apple's libm (macOS), ᶜ [CORE-MATH](https://core-math.gitlabpages.inria.fr/), ᵍ glibc, ᴸ [LLVM-libc](https://libc.llvm.org/), ᵐ [musl](https://musl.libc.org/), ˢ [GSL](https://www.gnu.org/software/gsl/), ᵏ [Cephes](https://www.netlib.org/cephes/), ᴹ [Metallic](https://github.com/jdh8/metallic-rs) and ᵖ [pxfm](https://github.com/awxkee/pxfm), several marks when they tie to the digits shown. Every library's own timings, in every rounding mode and also on inputs of every magnitude, and more timings and detailed notes are on the page linked from the function's name; [docs/timings/](docs/timings.md#the-files) has all of them in files.

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); they are denoted in parentheses. Where no search of hard-to-round inputs exists, there is no axiom either: a `_cr` function may then find that it cannot round its result, and reports the call on stderr and exits instead of returning (no input is known to do so). The theorem says that a run that returns is correctly rounded, and that no run fails where the axiom applies, which the table gives after its name.

### Complex functions

`mathri_complex.h` declares the complex versions of the functions in the table above by their ISO C names (`mathri_cexpf_pe0`, `mathri_csqrt_pe2`, …), those C23 only reserves (`cexp2`, `clog1p`, `csinpi`, …) included. Their suffixes say how the error is measured: with `_peN` the real and the imaginary part are each within 2<sup>N</sup> ulp of the part of the exact value *v*, in ulps of that part, as in [GNU MPC](https://www.multiprecision.org/); with `_pnN` each is within 2<sup>N</sup> ulp(|*v*|), and with `_pnNk` that bound grows with the condition of the function. Each function has one kind. The complex functions have no `_cr`, `_in` or vector versions. [docs/complex.md](docs/complex.md) lists the functions, their accuracy and the ones that are missing. `abi/exports.txt` does not cover their names yet.

### Special functions

`mathri_special.h` declares functions beyond the elementary ones, most of them not in ISO C, by their usual names: the error function's relatives (`erfcx`, `erfinv`, `dawson`, …), the normal distribution (`ndtr`, `ndtri`, `npdf`, …), activation functions and their kin (`gelu`, `silu`, `logistic`, `softmax2`, …), elliptic, exponential and Fresnel integrals, Bessel functions, trigonometric functions in degrees, reciprocal ones (`sec`, `coth`, …) and forms that avoid cancellation or overflow (`cosm1`, `exprel`, `sinc`, `log1pexp`, …). Their suffixes and promises are those above, with two more kinds of accuracy, `_pNk` and `_pNa`, for a few functions whose zeros cannot be bounded in ulps alone; not every function has both formats, `_cr` and `_in` exist for some of the binary32 ones only, and in binary64 the least `_pN` may be above `_p0`. [docs/special.md](docs/special.md) lists the functions, their accuracy and the axioms they assume.

## Validity

The validity of Mathri rests on the following:

1. **Specification.** Each program has a Lean theorem that states its accuracy against the exact real or complex function, as defined in Mathlib, FloatLib or Mathri itself: a maximum error in ulps (`_pN` and the complex functions), correct rounding (`_cr`) or a tight enclosure (`_in`). You have to trust that these statements say what you expect.
2. **Proof.** Lean checks that the program, written in an internal representation (IR) over FloatLib's model of IEEE 754 arithmetic, satisfies its theorem. This assumes nothing but Lean's three standard axioms and, for many `_cr` and `_in` functions, the TMD axioms [above](#functions). Exception flags are not covered, as FloatLib does not model them yet.
3. **Translation to C.** The printer from the IR to C, the handwritten C beneath it (e.g. `c/prelude.h`), the C compiler and the hardware are trusted, not formally verified.
4. **Tests.** The generated C is therefore also tested, mainly against MPFR (or reference tables made with it) and CORE-MATH, and mpmath for the complex functions. Univariate binary32 functions in `mathri.h` are tested on all 2<sup>32</sup> inputs, and the others on random and targeted inputs. The exception flags of the scalar `_cr` functions in `mathri.h`, except inexact, are only checked this way.

## Building

The C sources in [`c/`](c/) are generated from the proofs and committed, so Lean is not needed to use them:

```sh
make -C c -j                         # c/build/libmathri.a, with -O3 -march=native by default
make -C c -j CFLAGS='-O2 -mfma'      # or your own flags; the required ones below are always added
```

Link `c/build/libmathri.a` and include `c/mathri.h` (or `c/mathri_special.h`, `c/mathri_complex.h`); the build prints `MATHRI_FMA` (below). Any other build system can do the same: compile every `.c` file under `c/`, preferably into a static library so that only the functions in use get linked. The C is C99 with GNU C vector extensions (GCC or Clang) and no dependencies, not even libm. `mathri.h` can be read from C++ as well, and by other compilers (MSVC) for the scalar functions alone. The proofs rely on IEEE 754 binary32 and binary64 semantics, so it has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions are not proved for every input, and abort with a message on an input harder to round than their proofs allow: `mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` unless the exponent is an integer from -180 to 13113, `mathri_rootn_cr` unless `n` is from -4 to 4, and `mathri_compoundn_cr` outside a few ranges ([docs/compoundn.md](docs/compoundn.md#binary64-_cr-and-_in)). For the powers, `rootn` and `compoundn` this holds in every rounding mode, as for their interval versions (`_in`): a call that returns is correct.

To check the proofs and generate the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
tools/buildpar.py                    # checks every proof within a memory budget (a plain `lake build` may run out)
tools/buildpar.py --root MathriTMD   # optional: proves the axioms in parentheses above (~10 minutes each)
lake build mathri-emit               # the C printer
.lake/build/bin/mathri-emit c        # writes c/
tools/reftab.py                      # downloads the reference tables for the exhaustive tests
tools/check_c.py                     # tests binary32 against MPFR (exhaustively for one argument)
tools/check_c64.py                   # tests binary64 on random and hard-to-round inputs against MPFR
```

Complex and special functions have printers of their own. Both read functions or tables that `mathri-emit` prints, so print them again after it:

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
lake build mathri-emit-special
.lake/build/bin/mathri-emit-special c
```

The tests compile the C into their own archives under `build/` (with test-only code and `-O2`); link `c/build/libmathri.a` instead.

`mathri-emit` only prints functions whose proofs have been checked, and does not compile if any of them rests on an axiom beyond Lean's three and the TMD axioms. See [`DEVELOPING.md`](DEVELOPING.md) for more.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs behind the binary64 TMD axioms, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5, after multiple false starts (either by hand or by agents).

