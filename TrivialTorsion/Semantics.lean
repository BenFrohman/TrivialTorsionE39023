/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import TrivialTorsion.Height

/-!
# TrivialTorsion.Semantics

Semantics lock (Truth Gate) for the main theorem of the paper, version 1.1:

* `paper/torsion_note.tex`, sha256
  `a88504fdb7cdf608cb9d81c5aaa511345d2c2b9a9d540d98701f8fa04713175f`;
* `paper/torsion_note.pdf`, sha256
  `2cd6fb45917fcbd1419326f0c129b6009956a6e229b950c1857ef1a96fb20e2a`.

STATUS: APPROVED by Benjamin Stanley Frohman (chat 2026-12-02 03:15 CT: "Yes approve for your
entire plan"); see `truth-gate.lock.json`. `paper_claim` is written directly from the English of
Section 2 and the curve of Section 1; it never mentions `formal_claim`.
-/

namespace TrivialTorsion.Semantics

open WeierstrassCurve

/-- What the Lean development proves (statement of `torsion_eq_bot`). -/
def formal_claim : Prop :=
  AddCommGroup.torsion W.Point = ⊥

/-- Paper statement, transcribed directly from the English. The curve is written out from its
coefficients, and "torsion point" is read as "some positive multiple is the identity".

Source: `paper/torsion_note.tex` (version 1.1),
sha256 `a88504fdb7cdf608cb9d81c5aaa511345d2c2b9a9d540d98701f8fa04713175f`, Section 2, Theorem 1:

> "The rational torsion subgroup of \(E_0\) is trivial:
> \(E_0(\mathbb{Q})_{\mathrm{tors}} = \{O\}\)."

where, by Section 1, `E₀ : y² + xy + y = x³ − x² − 6x + 12` over `ℚ`, with
`[a₁,a₂,a₃,a₄,a₆] = [1,−1,1,−6,12]`. -/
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
