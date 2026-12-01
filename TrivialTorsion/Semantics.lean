/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import TrivialTorsion.Height

/-!
# TrivialTorsion.Semantics

Semantics lock (Truth Gate) for the main theorem of `paper/torsion_note.v1.0.tex`.

STATUS: DRAFT. `paper_claim` below is a proposed transcription; it has not been approved by the
author, so no lock is in force.
-/

namespace TrivialTorsion.Semantics

open WeierstrassCurve

/-- What the Lean development proves (statement of `torsion_eq_bot`). -/
def formal_claim : Prop :=
  AddCommGroup.torsion W.Point = ⊥

/-- Paper statement, transcribed directly from the English. The curve is written out from its
coefficients, and "torsion point" is read as "some positive multiple is the identity".

Source: `paper/torsion_note.v1.0.tex`,
sha256 `fefddbd0d62dcec6fc0f04415866169c831ad8d2d3e2563373ca96e4832e6d1a`, Section 2, Theorem 1:

> "The rational torsion subgroup of \(E\) is trivial:
> \(E(\mathbb{Q})_{\mathrm{tors}} = \{O\}\)."

where `E` is, by Section 1, the curve `E₀ : y² + xy + y = x³ − x² − 6x + 12` over `ℚ` (and the
short model is asserted isomorphic to it). -/
def paper_claim : Prop :=
  ∀ P : ({ a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -6, a₆ := 12 } : WeierstrassCurve ℚ).toAffine.Point,
    (∃ k : ℕ, 0 < k ∧ k • P = 0) → P = 0

theorem formal_claim_holds : formal_claim := torsion_eq_bot

theorem paper_of_formal (h : formal_claim) : paper_claim := by
  intro P ⟨k, hk, hkP⟩
  have hP : P ∈ AddCommGroup.torsion W.Point :=
    (AddCommGroup.mem_torsion _ P).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, hkP⟩)
  rw [h] at hP
  exact (AddSubgroup.mem_bot).mp hP

theorem formal_of_paper (h : paper_claim) : formal_claim := by
  show AddCommGroup.torsion W.Point = ⊥
  rw [eq_bot_iff]
  intro P hP
  rw [AddSubgroup.mem_bot]
  exact h P (isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _ P).mp hP))

/-- `formal_claim ↔ paper_claim`, both directions proved from the definitions. -/
theorem intended_correspondence : formal_claim ↔ paper_claim :=
  ⟨paper_of_formal, formal_of_paper⟩

theorem paper_claim_holds : paper_claim := paper_of_formal formal_claim_holds

end TrivialTorsion.Semantics
