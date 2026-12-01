/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# TrivialTorsion.Curve

The elliptic curve `E₀ : y² + xy + y = x³ − x² − 6x + 12` over `ℚ`, its discriminant, the integral
short Weierstrass model `Y² = X³ − 91X + 694` (with `X = 4x − 1`, `Y = 8y + 4x + 4`), and the point
counts of the reductions modulo `3` and `5`.
-/

namespace TrivialTorsion

open WeierstrassCurve WeierstrassCurve.Affine

/-- `E₀ : y² + xy + y = x³ − x² − 6x + 12`. -/
def E : WeierstrassCurve ℚ := { a₁ := 1, a₂ := -1, a₃ := 1, a₄ := -6, a₆ := 12 }

/-- `E₀` in affine coordinates. -/
abbrev W : WeierstrassCurve.Affine ℚ := E.toAffine

lemma W_a₁ : W.a₁ = 1 := rfl
lemma W_a₂ : W.a₂ = -1 := rfl
lemma W_a₃ : W.a₃ = 1 := rfl
lemma W_a₄ : W.a₄ = -6 := rfl
lemma W_a₆ : W.a₆ = 12 := rfl

/-- The discriminant of `E₀` is `−39023` (a prime), so `E₀` is an elliptic curve with good
reduction at every prime other than `39023`. -/
theorem E_Δ : E.Δ = -39023 := by
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E]

theorem prime_39023 : Nat.Prime 39023 := by norm_num

/-- The Weierstrass equation of `E₀` at a point of `W`. -/
theorem eqn {x y : ℚ} (h : W.Nonsingular x y) : y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - 6 * x + 12 := by
  have h1 := ((nonsingular_iff' x y).mp h).1
  rw [equation_iff] at h1
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆] at h1
  linear_combination h1

/-- The integral short Weierstrass model `Y² = X³ − 91X + 694` of `E₀`: with `X = 4x − 1` and
`Y = 8y + 4x + 4`, the defining polynomials differ by the factor `64`. -/
theorem short_model_identity (x y : ℚ) :
    (8 * y + 4 * x + 4) ^ 2 - ((4 * x - 1) ^ 3 - 91 * (4 * x - 1) + 694)
      = 64 * ((y ^ 2 + x * y + y) - (x ^ 3 - x ^ 2 - 6 * x + 12)) := by
  ring

/-- Discriminant of the short model: `−16(4(−91)³ + 27·694²) = −159838208 = −2¹²·39023`. -/
theorem short_model_disc : -16 * (4 * (-91 : ℤ) ^ 3 + 27 * 694 ^ 2) = -159838208 ∧
    (159838208 : ℤ) = 2 ^ 12 * 39023 := by
  norm_num

/-- The model `Y² = X³ − 91X + 698` printed in version 1.0 of the note is not obtained from `E₀`
by this substitution: at `(x, y) = (0, 0)` the two sides differ. -/
theorem printed_model_mismatch :
    (8 * (0 : ℚ) + 4 * 0 + 4) ^ 2 - ((4 * 0 - 1) ^ 3 - 91 * (4 * 0 - 1) + 698)
      ≠ 64 * ((0 ^ 2 + 0 * 0 + 0) - (0 ^ 3 - 0 ^ 2 - 6 * 0 + 12)) := by
  norm_num

/-- Affine points of `E₀` modulo `3`: there are `6`, so `#Ẽ(𝔽₃) = 7`. -/
theorem card_affine_mod3 :
    (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 =>
      p.2 ^ 2 + p.1 * p.2 + p.2 = p.1 ^ 3 - p.1 ^ 2 - 6 * p.1 + 12)).card = 6 := by
  decide +kernel

/-- Affine points of `E₀` modulo `5`: there are `7`, so `#Ẽ(𝔽₅) = 8`. -/
theorem card_affine_mod5 :
    (Finset.univ.filter (fun p : ZMod 5 × ZMod 5 =>
      p.2 ^ 2 + p.1 * p.2 + p.2 = p.1 ^ 3 - p.1 ^ 2 - 6 * p.1 + 12)).card = 7 := by
  decide +kernel

/-- The model `Y² = X³ − 91X + 698` of version 1.0 has no affine point modulo `3`
(this is the count `#E(𝔽₃) = 1` of that version; it is not a count for `E₀`). -/
theorem card_affine_mod3_printed_model :
    (Finset.univ.filter (fun p : ZMod 3 × ZMod 3 =>
      p.2 ^ 2 = p.1 ^ 3 - 91 * p.1 + 698)).card = 0 := by
  decide +kernel

/-- Reduction modulo `3` of `E₀`'s short model: `X³ − 91X + 694 ≡ X³ + 2X + 1 (mod 3)` takes the
value `1` at every `X ∈ 𝔽₃`, and `1` is a square, so each `X` gives two points. -/
theorem short_model_mod3 (X : ZMod 3) : X ^ 3 - 91 * X + 694 = 1 := by
  revert X; decide +kernel

/-! ### The Nagell–Lutz search on the short model

On `Y² = X³ − 91X + 694`, `Y² ∣ Δ = −2¹²·39023` forces `Y ∣ 2⁶`. The integral points with
`Y ∈ {0, ±1, ±2, ±4, ±8, ±16, ±32, ±64}` are exactly `(−6, ±32)`, `(−5, ±32)`, `(11, ±32)`. -/

/-- Admissible Nagell–Lutz `Y`-values. -/
def nlY : Finset ℤ := {0, 1, -1, 2, -2, 4, -4, 8, -8, 16, -16, 32, -32, 64, -64}

theorem nl_X_bound (X Y : ℤ) (hY : Y ∈ nlY) (h : Y ^ 2 = X ^ 3 - 91 * X + 694) :
    -19 ≤ X ∧ X ≤ 19 := by
  have hY2 : Y ^ 2 ≤ 4096 := by
    simp only [nlY, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> norm_num
  have hY0 : 0 ≤ Y ^ 2 := sq_nonneg Y
  constructor
  · by_contra hX
    push_neg at hX
    have a : 0 ≤ -20 - X := by linarith
    have c : 0 ≤ X ^ 2 - 400 := by nlinarith [mul_nonneg a (by linarith : (0 : ℤ) ≤ 20 - X)]
    nlinarith [mul_nonneg a c]
  · by_contra hX
    push_neg at hX
    have a : 0 ≤ X - 20 := by linarith
    have c : 0 ≤ X ^ 2 - 400 := by nlinarith [mul_nonneg a (by linarith : (0 : ℤ) ≤ X + 20)]
    nlinarith [mul_nonneg a c]

theorem nl_search_finite :
    ∀ X ∈ Finset.Icc (-19 : ℤ) 19, ∀ Y ∈ nlY, Y ^ 2 = X ^ 3 - 91 * X + 694 →
      (X = -6 ∨ X = -5 ∨ X = 11) ∧ (Y = 32 ∨ Y = -32) := by
  decide +kernel

theorem nagell_lutz_search (X Y : ℤ) (hY : Y ∈ nlY) (h : Y ^ 2 = X ^ 3 - 91 * X + 694) :
    (X = -6 ∨ X = -5 ∨ X = 11) ∧ (Y = 32 ∨ Y = -32) := by
  obtain ⟨h1, h2⟩ := nl_X_bound X Y hY h
  exact nl_search_finite X (Finset.mem_Icc.mpr ⟨h1, h2⟩) Y hY h

end TrivialTorsion
