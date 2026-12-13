# Photoacoustic response in Lean 4

An exact calculation for an idealized example of the photoacoustic forward
model in P. R. Crippa, A. Vecli and C. Viappiani,
*Time-resolved photoacoustic spectroscopy: New developments of an old idea*,
§2.3, equations (14)–(15).
[DOI](https://doi.org/10.1016/1011-1344(93)06959-7)

## What is proved

- [Convolution.lean](PhotoacousticResponse/Convolution.lean) integrates a
  single exponential decay with an idealized single-exponential instrument
  response. For time `t ≥ 0`, the result is
  `(exp(-a*t) - exp(-b*t)) / (b-a)` if `a ≠ b`, and
  `t * exp(-a*t)` if `a = b`. The two cases are proved directly from the
  interval integral. The waveform is unchanged when the two rates are
  exchanged in this unit-amplitude model.
- [Calibration.lean](PhotoacousticResponse/Calibration.lean) proves that for
  `Δ > 0` and an unknown nonzero constant gain, the ratio
  `S(2Δ)/S(Δ) = exp(-a*Δ) + exp(-b*Δ)`. This holds also when the rates
  coincide. If the instrument rate `b` is known, subtracting its term
  identifies the single remaining rate uniquely in the noiseless model.
  Without calibration the trace cannot distinguish the two rate labels.

This is a synthetic mathematical example. The paper uses a separately
measured reference waveform; the single-exponential reference here is an
extra simplifying assumption. No experimental data, fitting procedure,
estimate of instrument resolution, or biological model is formalized.
The equality at coincident rates is proved by direct integration; the
continuity of the divided-difference expression is not needed for this proof.

Developed with AI assistance.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
lake build
lake env lean Checks.lean
```
