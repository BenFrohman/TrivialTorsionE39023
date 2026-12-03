# TrivialTorsionE39023

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24730553.svg)](https://doi.org/10.5281/zenodo.24730553) [![Kernel certificate](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/kernel-certificate.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![Truth gate](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/truth-gate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff). Zenodo DOI: [10.5281/zenodo.24730553](https://doi.org/10.5281/zenodo.24730553).


Copyright (c) 2026 Benjamin Stanley Frohman. Author: Benjamin Stanley Frohman.
Lean code: Apache-2.0 (see `LICENSE`, `NOTICE`). Paper: CC BY 4.0 (DOI 10.5281/zenodo.24730553).

Lean 4 (v4.26.0, Mathlib v4.26.0) proof that

    E₀ : y² + xy + y = x³ − x² − 6x + 12   (Δ = −39023, prime)

has trivial rational torsion, `AddCommGroup.torsion W.Point = ⊥` (`TrivialTorsion.torsion_eq_bot`),
for Mathlib's group law on `WeierstrassCurve.Affine.Point`.

## Contents

- `TrivialTorsion/Curve.lean`: the curve, `Δ = −39023`, the short model `Y² = X³ − 91X + 694`
  (`X = 4x − 1`, `Y = 8y + 4x + 4`, `Δ = −2¹²·39023`), point counts `#Ẽ(𝔽₃) = 7`, `#Ẽ(𝔽₅) = 8`,
  the fact that the model `Y² = X³ − 91X + 698` printed in v1.0 of the note is a different curve,
  and the complete Nagell–Lutz search on the short model (integral points with `Y ∣ 64` are exactly
  `(−6, ±32)`, `(−5, ±32)`, `(11, ±32)`).
- `TrivialTorsion/Height.lean`: the torsion theorem by naive height and duplication: a non-zero
  point always has `H(2P) > H(P)` (two explicit Bézout identities plus a kernel-checked search over
  `|m| ≤ 134`, `1 ≤ n ≤ 48`), so no non-zero point has finite order.
- `TrivialTorsion/Semantics.lean`: semantics lock for Theorem 1 of the paper (version 1.1, `paper/torsion_note.tex`), approved by the author on 2 December 2026; `truth-gate.lock.json` pins the paper hashes and is checked by the Truth gate workflow (`scripts/verify_truth_gate.py --require-approved`).
- `scripts/Axioms.lean`: `#print axioms` for every theorem; CI checks only `propext`,
  `Classical.choice`, `Quot.sound` occur.

The Nagell–Lutz theorem and the injectivity of reduction on torsion are not in Mathlib and are not
used; the torsion theorem does not depend on them.

## Certificate

`.github/workflows/kernel-certificate.yml` runs `lake build` with this repository's
`lean-toolchain` and `lake-manifest.json`, scans the full log for `declaration uses sorry`, runs
`#print axioms`, and uploads the build log, axiom report and manifest as the `kernel-certificate`
artifact. No local builds are used for certification.
