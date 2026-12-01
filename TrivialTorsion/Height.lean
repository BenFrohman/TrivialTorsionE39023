/-
Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under the Apache License, Version 2.0.
Author: Benjamin Stanley Frohman
-/
import TrivialTorsion.Curve

/-!
# TrivialTorsion.Height

`E₀(ℚ)_tors = {O}` for `E₀ : y² + xy + y = x³ − x² − 6x + 12`, with Mathlib's group law.

Proof (naive height and duplication; no formal groups, no Nagell–Lutz theorem):

1. For a rational point `P = (x, y)` with `x = m/n` in lowest terms and `2P ≠ O`,
   `x(2P) = A/D`, `A = m⁴ + 11m²n² − 98mn³ + 67n⁴`, `D = 4m³n − 3m²n² − 22mn³ + 49n⁴`
   (`double_x`, `cast_Apoly`, `cast_Dpoly`).
2. Two Bézout identities `F₁A + G₁D = 39023·n⁷`, `F₂A + G₂D = 39023·m⁷` with explicit integral
   cubic forms give `n⁷ ≤ 1848·M³·H(2P)` and `|m|⁷ ≤ 2406042·M³·H(2P)`, `M = max(|m|, n)`
   (`growth`).
3. If `H(2P) ≤ H(P) = M` then `|m| ≤ 134` and `n ≤ 48` (`box_of_growth`), and a kernel-checked
   search over that box shows `H(2P) > H(P)` for every such `x` (`allOK_48`). Hence
   `H(2P) > H(P)` for every rational point with `2P ≠ O` (`no_bounded_double`).
4. `E₀` has no rational `2`-torsion: `2P = O` forces `4x³ − 3x² − 22x + 49 = 0`, whose rational
   roots would satisfy `|m| ≤ 49`, `n ≤ 4`; the same search rules them out (`no_two_torsion`).
5. A torsion point `P ≠ O` has a finite orbit `{kP}`; a point `Q` of maximal height in it has
   `H(2Q) ≤ H(Q)`, contradicting 3 (`torsion_trivial`).
-/

namespace TrivialTorsion

open WeierstrassCurve WeierstrassCurve.Affine

/-- Naive height of a rational number. -/
def ht (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem one_le_ht (q : ℚ) : 1 ≤ ht q :=
  le_max_of_le_right (Nat.one_le_iff_ne_zero.mpr q.den_nz)

/-- Naive height of a point: `H(O) = 0`, `H(x, y) = ht x`. -/
def H : W.Point → ℕ
  | .zero => 0
  | @Point.some _ _ _ x _ _ => ht x

theorem H_zero : H 0 = 0 := rfl

theorem one_le_H {P : W.Point} (hP : P ≠ 0) : 1 ≤ H P := by
  cases P with
  | zero => exact absurd rfl hP
  | @some x y h => exact one_le_ht x

/-! ### Duplication -/

theorem double_x {x y : ℚ} (h : W.Nonsingular x y) (hy : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) * (4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49)
      = x ^ 4 + 11 * x ^ 2 - 98 * x + 67 := by
  have heq := eqn h
  have hd : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have e : 2 * y + x + 1 = y - W.negY x y := by
    simp only [negY, W_a₁, W_a₃]; ring
  have hs : W.slope x x y y * (2 * y + x + 1) = 3 * x ^ 2 - 2 * x - 6 - y := by
    rw [slope_of_Y_ne rfl hy, e, div_mul_cancel₀ _ hd]
    simp only [W_a₁, W_a₂, W_a₄]; ring
  have hx2 : W.addX x x (W.slope x x y y)
      = W.slope x x y y ^ 2 + W.slope x x y y + 1 - 2 * x := by
    simp only [addX, W_a₁, W_a₂]; ring
  have hψ : 4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49 = (2 * y + x + 1) ^ 2 := by
    linear_combination (-4) * heq
  rw [hx2, hψ]
  calc (W.slope x x y y ^ 2 + W.slope x x y y + 1 - 2 * x) * (2 * y + x + 1) ^ 2
      = (W.slope x x y y * (2 * y + x + 1)) ^ 2
          + (W.slope x x y y * (2 * y + x + 1)) * (2 * y + x + 1)
          + (1 - 2 * x) * (2 * y + x + 1) ^ 2 := by ring
    _ = (3 * x ^ 2 - 2 * x - 6 - y) ^ 2 + (3 * x ^ 2 - 2 * x - 6 - y) * (2 * y + x + 1)
          + (1 - 2 * x) * (2 * y + x + 1) ^ 2 := by rw [hs]
    _ = x ^ 4 + 11 * x ^ 2 - 98 * x + 67 := by linear_combination (3 - 8 * x) * heq

/-- Homogenized numerator of `x(2P)`. -/
def Apoly (m n : ℤ) : ℤ := m ^ 4 + 11 * m ^ 2 * n ^ 2 - 98 * m * n ^ 3 + 67 * n ^ 4

/-- Homogenized denominator of `x(2P)`. -/
def Dpoly (m n : ℤ) : ℤ := 4 * m ^ 3 * n - 3 * m ^ 2 * n ^ 2 - 22 * m * n ^ 3 + 49 * n ^ 4

theorem cast_Apoly (m n : ℤ) (hn : (n : ℚ) ≠ 0) :
    (Apoly m n : ℚ) = (n : ℚ) ^ 4 * (((m : ℚ) / n) ^ 4 + 11 * ((m : ℚ) / n) ^ 2
      - 98 * ((m : ℚ) / n) + 67) := by
  simp only [Apoly]; push_cast; field_simp; ring

theorem cast_Dpoly (m n : ℤ) (hn : (n : ℚ) ≠ 0) :
    (Dpoly m n : ℚ) = (n : ℚ) ^ 4 * (4 * ((m : ℚ) / n) ^ 3 - 3 * ((m : ℚ) / n) ^ 2
      - 22 * ((m : ℚ) / n) + 49) := by
  simp only [Dpoly]; push_cast; field_simp; ring

/-! ### Bézout identities and the height inequality -/

def F1 (m n : ℤ) : ℤ := 48 * m ^ 2 * n - 24 * m * n ^ 2 - 361 * n ^ 3
def G1 (m n : ℤ) : ℤ := -12 * m ^ 3 - 3 * m ^ 2 * n - 110 * m * n ^ 2 + 1290 * n ^ 3
def F2 (m n : ℤ) : ℤ := 39023 * m ^ 3 - 33100 * m ^ 2 * n - 183388 * m * n ^ 2 + 489216 * n ^ 3
def G2 (m n : ℤ) : ℤ := 8275 * m ^ 3 - 55260 * m ^ 2 * n + 928852 * m * n ^ 2 - 668928 * n ^ 3

theorem bezout_n (m n : ℤ) : F1 m n * Apoly m n + G1 m n * Dpoly m n = 39023 * n ^ 7 := by
  simp only [F1, G1, Apoly, Dpoly]; ring

theorem bezout_m (m n : ℤ) : F2 m n * Apoly m n + G2 m n * Dpoly m n = 39023 * m ^ 7 := by
  simp only [F2, G2, Apoly, Dpoly]; ring

theorem cubic_bound (c0 c1 c2 c3 m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) :
    |c0 * m ^ 3 + c1 * m ^ 2 * n + c2 * m * n ^ 2 + c3 * n ^ 3|
      ≤ (|c0| + |c1| + |c2| + |c3|) * M ^ 3 := by
  have ha := abs_nonneg m
  have hb := abs_nonneg n
  have hM : 0 ≤ M := le_trans ha hm
  have t0 : |c0 * m ^ 3| ≤ |c0| * M ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hm 3) (abs_nonneg _)
  have t1 : |c1 * m ^ 2 * n| ≤ |c1| * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |m| ^ 2 * |n| ≤ M ^ 2 * M :=
          mul_le_mul (pow_le_pow_left₀ ha hm 2) hn hb (pow_nonneg hM 2)
      _ = M ^ 3 := by ring
  have t2 : |c2 * m * n ^ 2| ≤ |c2| * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |m| * |n| ^ 2 ≤ M * M ^ 2 :=
          mul_le_mul hm (pow_le_pow_left₀ hb hn 2) (pow_nonneg hb 2) hM
      _ = M ^ 3 := by ring
  have t3 : |c3 * n ^ 3| ≤ |c3| * M ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hn 3) (abs_nonneg _)
  have tri : |c0 * m ^ 3 + c1 * m ^ 2 * n + c2 * m * n ^ 2 + c3 * n ^ 3|
      ≤ |c0 * m ^ 3| + |c1 * m ^ 2 * n| + |c2 * m * n ^ 2| + |c3 * n ^ 3| := by
    calc _ ≤ |c0 * m ^ 3 + c1 * m ^ 2 * n + c2 * m * n ^ 2| + |c3 * n ^ 3| := abs_add_le _ _
      _ ≤ |c0 * m ^ 3 + c1 * m ^ 2 * n| + |c2 * m * n ^ 2| + |c3 * n ^ 3| :=
          add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := add_le_add_right (add_le_add_right (abs_add_le _ _) _) _
  calc _ ≤ |c0 * m ^ 3| + |c1 * m ^ 2 * n| + |c2 * m * n ^ 2| + |c3 * n ^ 3| := tri
    _ ≤ |c0| * M ^ 3 + |c1| * M ^ 3 + |c2| * M ^ 3 + |c3| * M ^ 3 := by linarith
    _ = _ := by ring

theorem F1_bound (m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) : |F1 m n| ≤ 433 * M ^ 3 := by
  have h := cubic_bound 0 48 (-24) (-361) m n M hm hn
  have e : F1 m n = 0 * m ^ 3 + 48 * m ^ 2 * n + (-24) * m * n ^ 2 + (-361) * n ^ 3 := by
    simp only [F1]; ring
  have c : (|(0 : ℤ)| + |(48 : ℤ)| + |(-24 : ℤ)| + |(-361 : ℤ)|) = 433 := by norm_num
  rw [e]; rw [c] at h; exact h

theorem G1_bound (m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) : |G1 m n| ≤ 1415 * M ^ 3 := by
  have h := cubic_bound (-12) (-3) (-110) 1290 m n M hm hn
  have e : G1 m n = (-12) * m ^ 3 + (-3) * m ^ 2 * n + (-110) * m * n ^ 2 + 1290 * n ^ 3 := by
    simp only [G1]; ring
  have c : (|(-12 : ℤ)| + |(-3 : ℤ)| + |(-110 : ℤ)| + |(1290 : ℤ)|) = 1415 := by norm_num
  rw [e]; rw [c] at h; exact h

theorem F2_bound (m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) : |F2 m n| ≤ 744727 * M ^ 3 := by
  have h := cubic_bound 39023 (-33100) (-183388) 489216 m n M hm hn
  have e : F2 m n
      = 39023 * m ^ 3 + (-33100) * m ^ 2 * n + (-183388) * m * n ^ 2 + 489216 * n ^ 3 := by
    simp only [F2]; ring
  have c : (|(39023 : ℤ)| + |(-33100 : ℤ)| + |(-183388 : ℤ)| + |(489216 : ℤ)|) = 744727 := by
    norm_num
  rw [e]; rw [c] at h; exact h

theorem G2_bound (m n M : ℤ) (hm : |m| ≤ M) (hn : |n| ≤ M) : |G2 m n| ≤ 1661315 * M ^ 3 := by
  have h := cubic_bound 8275 (-55260) 928852 (-668928) m n M hm hn
  have e : G2 m n
      = 8275 * m ^ 3 + (-55260) * m ^ 2 * n + 928852 * m * n ^ 2 + (-668928) * n ^ 3 := by
    simp only [G2]; ring
  have c : (|(8275 : ℤ)| + |(-55260 : ℤ)| + |(928852 : ℤ)| + |(-668928 : ℤ)|) = 1661315 := by
    norm_num
  rw [e]; rw [c] at h; exact h

/-- Height growth under duplication. -/
theorem growth {m n : ℤ} (hn : 0 < n) (hcop : IsCoprime m n) (hD : Dpoly m n ≠ 0)
    (r : ℚ) (hr : r = (Apoly m n : ℚ) / (Dpoly m n : ℚ)) :
    n ^ 7 ≤ 1848 * (max |m| n) ^ 3 * (ht r : ℤ) ∧
      |m| ^ 7 ≤ 2406042 * (max |m| n) ^ 3 * (ht r : ℤ) := by
  obtain ⟨t, hA, hDt⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (Apoly m n) hD
  rw [← hr] at hA hDt
  have hM0 : 0 ≤ max |m| n := le_trans (abs_nonneg m) (le_max_left _ _)
  have hmM : |m| ≤ max |m| n := le_max_left _ _
  have hnM : |n| ≤ max |m| n := by rw [abs_of_pos hn]; exact le_max_right _ _
  have hM3 : 0 ≤ (max |m| n) ^ 3 := pow_nonneg hM0 3
  have hh : (ht r : ℤ) = max |r.num| (r.den : ℤ) := by
    simp only [ht, Nat.cast_max, Int.natCast_natAbs]
  have hnum : |r.num| ≤ (ht r : ℤ) := by rw [hh]; exact le_max_left _ _
  have hden : (r.den : ℤ) ≤ (ht r : ℤ) := by rw [hh]; exact le_max_right _ _
  have h0 : (0 : ℤ) ≤ (ht r : ℤ) := Nat.cast_nonneg _
  have htA : t ∣ Apoly m n := ⟨r.num, hA⟩
  have htD : t ∣ Dpoly m n := ⟨r.den, hDt⟩
  have ht1 : t ∣ 39023 * n ^ 7 := by
    rw [← bezout_n m n]
    exact dvd_add (dvd_mul_of_dvd_right htA _) (dvd_mul_of_dvd_right htD _)
  have ht2 : t ∣ 39023 * m ^ 7 := by
    rw [← bezout_m m n]
    exact dvd_add (dvd_mul_of_dvd_right htA _) (dvd_mul_of_dvd_right htD _)
  obtain ⟨u, v, huv⟩ := (hcop.pow : IsCoprime (m ^ 7) (n ^ 7))
  have ht3 : t ∣ 39023 := by
    have e : (39023 : ℤ) = u * (39023 * m ^ 7) + v * (39023 * n ^ 7) := by
      linear_combination (-39023) * huv
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ht2 _) (dvd_mul_of_dvd_right ht1 _)
  have htabs : |t| ≤ 39023 := Int.le_of_dvd (by norm_num) ((abs_dvd t 39023).mpr ht3)
  have hAb : |Apoly m n| ≤ |t| * (ht r : ℤ) := by
    rw [hA, abs_mul]; exact mul_le_mul_of_nonneg_left hnum (abs_nonneg t)
  have hDb : |Dpoly m n| ≤ |t| * (ht r : ℤ) := by
    rw [hDt, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℤ) ≤ (r.den : ℤ))]
    exact mul_le_mul_of_nonneg_left hden (abs_nonneg t)
  have hth : 0 ≤ |t| * (ht r : ℤ) := mul_nonneg (abs_nonneg t) h0
  have p5 : |t| * (ht r : ℤ) ≤ 39023 * (ht r : ℤ) := mul_le_mul_of_nonneg_right htabs h0
  constructor
  · have key : 39023 * n ^ 7 ≤ |F1 m n| * |Apoly m n| + |G1 m n| * |Dpoly m n| := by
      rw [← bezout_n m n, ← abs_mul, ← abs_mul]
      exact le_trans (le_abs_self _) (abs_add_le _ _)
    have p1 : |F1 m n| * |Apoly m n| ≤ (433 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ)) :=
      mul_le_mul (F1_bound m n _ hmM hnM) hAb (abs_nonneg _) (mul_nonneg (by norm_num) hM3)
    have p2 : |G1 m n| * |Dpoly m n| ≤ (1415 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ)) :=
      mul_le_mul (G1_bound m n _ hmM hnM) hDb (abs_nonneg _) (mul_nonneg (by norm_num) hM3)
    have p3 : (1848 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ))
        ≤ (1848 * (max |m| n) ^ 3) * (39023 * (ht r : ℤ)) :=
      mul_le_mul_of_nonneg_left p5 (mul_nonneg (by norm_num) hM3)
    have : 39023 * n ^ 7 ≤ 39023 * (1848 * (max |m| n) ^ 3 * (ht r : ℤ)) := by
      nlinarith [key, p1, p2, p3]
    exact le_of_mul_le_mul_left this (by norm_num)
  · have e : 39023 * |m| ^ 7 = |F2 m n * Apoly m n + G2 m n * Dpoly m n| := by
      rw [bezout_m, abs_mul, abs_pow]; norm_num
    have key : 39023 * |m| ^ 7 ≤ |F2 m n| * |Apoly m n| + |G2 m n| * |Dpoly m n| := by
      rw [e, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have p1 : |F2 m n| * |Apoly m n| ≤ (744727 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ)) :=
      mul_le_mul (F2_bound m n _ hmM hnM) hAb (abs_nonneg _) (mul_nonneg (by norm_num) hM3)
    have p2 : |G2 m n| * |Dpoly m n| ≤ (1661315 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ)) :=
      mul_le_mul (G2_bound m n _ hmM hnM) hDb (abs_nonneg _) (mul_nonneg (by norm_num) hM3)
    have p3 : (2406042 * (max |m| n) ^ 3) * (|t| * (ht r : ℤ))
        ≤ (2406042 * (max |m| n) ^ 3) * (39023 * (ht r : ℤ)) :=
      mul_le_mul_of_nonneg_left p5 (mul_nonneg (by norm_num) hM3)
    have : 39023 * |m| ^ 7 ≤ 39023 * (2406042 * (max |m| n) ^ 3 * (ht r : ℤ)) := by
      nlinarith [key, p1, p2, p3]
    exact le_of_mul_le_mul_left this (by norm_num)

/-- If the height does not grow, `x = m/n` lies in the box `|m| ≤ 134`, `n ≤ 48`. -/
theorem box_of_growth {m n h : ℤ} (hn : 0 < n) (hle : h ≤ max |m| n)
    (g1 : n ^ 7 ≤ 1848 * (max |m| n) ^ 3 * h)
    (g2 : |m| ^ 7 ≤ 2406042 * (max |m| n) ^ 3 * h) : |m| ≤ 134 ∧ n ≤ 48 := by
  have hM1 : 1 ≤ max |m| n := le_trans (by omega : (1 : ℤ) ≤ n) (le_max_right _ _)
  have hM0 : 0 ≤ max |m| n := by linarith
  have hmM : |m| ≤ max |m| n := le_max_left _ _
  have hM3 : 0 ≤ (max |m| n) ^ 3 := pow_nonneg hM0 3
  have hM4 : 0 < (max |m| n) ^ 4 := pow_pos (by linarith) 4
  have g1' : n ^ 7 ≤ 1848 * (max |m| n) ^ 4 := by
    calc n ^ 7 ≤ 1848 * (max |m| n) ^ 3 * h := g1
      _ ≤ 1848 * (max |m| n) ^ 3 * (max |m| n) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hM3)
      _ = 1848 * (max |m| n) ^ 4 := by ring
  have g2' : |m| ^ 7 ≤ 2406042 * (max |m| n) ^ 4 := by
    calc |m| ^ 7 ≤ 2406042 * (max |m| n) ^ 3 * h := g2
      _ ≤ 2406042 * (max |m| n) ^ 3 * (max |m| n) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hM3)
      _ = 2406042 * (max |m| n) ^ 4 := by ring
  have hM7 : (max |m| n) ^ 7 ≤ 2406042 * (max |m| n) ^ 4 := by
    rcases le_total |m| n with hmn | hmn
    · rw [max_eq_right hmn] at g1' ⊢
      have : 0 ≤ n ^ 4 := by positivity
      linarith
    · rw [max_eq_left hmn] at g2' ⊢
      exact g2'
  have hM3le : (max |m| n) ^ 3 ≤ 2406042 := by
    have : (max |m| n) ^ 3 * (max |m| n) ^ 4 ≤ 2406042 * (max |m| n) ^ 4 := by
      calc (max |m| n) ^ 3 * (max |m| n) ^ 4 = (max |m| n) ^ 7 := by ring
        _ ≤ _ := hM7
    exact le_of_mul_le_mul_right this hM4
  have hM134 : max |m| n ≤ 134 := by
    by_contra hc
    push_neg at hc
    have hc' := Int.lt_iff_add_one_le.mp hc
    have : (135 : ℤ) ^ 3 ≤ (max |m| n) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at this
    linarith
  have hn48 : n ≤ 48 := by
    by_contra hc
    push_neg at hc
    have a : (49 : ℤ) ^ 7 ≤ n ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
    have b : (max |m| n) ^ 4 ≤ 134 ^ 4 := pow_le_pow_left₀ hM0 hM134 4
    norm_num at a b
    linarith
  exact ⟨le_trans hmM hM134, hn48⟩

/-- Rational roots `m/n` of `4x³ − 3x² − 22x + 49` would have `|m| ∣ 49`, `n ∣ 4`. -/
theorem root_bound {m n : ℤ} (hn : 0 < n) (hcop : IsCoprime m n) (hD : Dpoly m n = 0) :
    |m| ≤ 49 ∧ n ≤ 4 := by
  have hC : 4 * m ^ 3 - 3 * m ^ 2 * n - 22 * m * n ^ 2 + 49 * n ^ 3 = 0 := by
    have e : Dpoly m n = n * (4 * m ^ 3 - 3 * m ^ 2 * n - 22 * m * n ^ 2 + 49 * n ^ 3) := by
      simp only [Dpoly]; ring
    rw [e] at hD
    rcases mul_eq_zero.mp hD with h | h
    · omega
    · exact h
  have hn4 : n ∣ 4 := by
    have h1 : n ∣ 4 * m ^ 3 := ⟨3 * m ^ 2 + 22 * m * n - 49 * n ^ 2, by linear_combination hC⟩
    exact (hcop.symm.pow_right (n := 3)).dvd_of_dvd_mul_right h1
  have hm49 : m ∣ 49 := by
    have h1 : m ∣ 49 * n ^ 3 :=
      ⟨-(4 * m ^ 2 - 3 * m * n - 22 * n ^ 2), by linear_combination hC⟩
    exact (hcop.pow_right (n := 3)).dvd_of_dvd_mul_right h1
  exact ⟨Int.le_of_dvd (by norm_num) ((abs_dvd m 49).mpr hm49), Int.le_of_dvd (by norm_num) hn4⟩

/-! ### The finite search (checked by the kernel) -/

/-- The cell `x = m/n`: either `gcd(m, n) ≠ 1`, or `D(m, n) ≠ 0` and `ht(A/D) > max(|m|, n)`. -/
def cellOK (m n : ℤ) : Bool :=
  decide (Int.gcd m n ≠ 1 ∨
    (Dpoly m n ≠ 0 ∧ max m.natAbs n.natAbs < ht (Rat.divInt (Apoly m n) (Dpoly m n))))

/-- Row `n`: cells `m = j − 134` for `j = 0, …, k`. -/
def rowOK (n : ℤ) : ℕ → Bool
  | 0 => cellOK (((0 : ℕ) : ℤ) - 134) n
  | j + 1 => cellOK (((j + 1 : ℕ) : ℤ) - 134) n && rowOK n j

/-- Rows `n = 1, …, k`, each over `m ∈ [−134, 134]`. -/
def allOK : ℕ → Bool
  | 0 => true
  | k + 1 => rowOK ((k + 1 : ℕ) : ℤ) 268 && allOK k

theorem allOK_48 : allOK 48 = true := by decide +kernel

theorem rowOK_spec (n : ℤ) :
    ∀ j : ℕ, rowOK n j = true → ∀ i : ℕ, i ≤ j → cellOK ((i : ℤ) - 134) n = true
  | 0, h, i, hi => by
    have : i = 0 := by omega
    subst this
    simpa [rowOK] using h
  | j + 1, h, i, hi => by
    simp only [rowOK, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact rowOK_spec n j h.2 i (by omega)
    · have : i = j + 1 := by omega
      subst this
      simpa using h.1

theorem allOK_spec :
    ∀ k : ℕ, allOK k = true → ∀ l : ℕ, 1 ≤ l → l ≤ k → rowOK (l : ℤ) 268 = true
  | 0, _, l, h1, h2 => by omega
  | k + 1, h, l, h1, h2 => by
    simp only [allOK, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge l (k + 1) with hlt | hge
    · exact allOK_spec k h.2 l h1 (by omega)
    · have : l = k + 1 := by omega
      subst this
      simpa using h.1

theorem cell_of_box {m n : ℤ} (hm : |m| ≤ 134) (hn1 : 1 ≤ n) (hn : n ≤ 48) :
    cellOK m n = true := by
  obtain ⟨hm1, hm2⟩ := abs_le.mp hm
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = m + 134 := ⟨(m + 134).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hrow := allOK_spec 48 allOK_48 l (by omega) (by omega)
  rw [hl] at hrow
  have hcell := rowOK_spec n 268 hrow i (by omega)
  have e : (i : ℤ) - 134 = m := by omega
  rw [e] at hcell
  exact hcell

/-! ### No rational 2-torsion, height growth, and the theorem -/

theorem num_den_facts (q : ℚ) :
    (0 : ℤ) < (q.den : ℤ) ∧ IsCoprime q.num (q.den : ℤ) ∧ q = (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
  refine ⟨by exact_mod_cast q.den_pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  · push_cast
    exact (Rat.num_div_den q).symm

theorem no_two_torsion {x y : ℚ} (h : W.Nonsingular x y) : y ≠ W.negY x y := by
  intro hy
  obtain ⟨hn, hcop, hx⟩ := num_den_facts x
  generalize x.num = m at hn hcop hx
  generalize ((x.den : ℤ)) = n at hn hcop hx
  have heq := eqn h
  have hd : 2 * y + x + 1 = 0 := by
    have : y = -y - 1 * x - 1 := by simpa only [negY, W_a₁, W_a₃] using hy
    linear_combination this
  have hψ : 4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49 = 0 := by
    have e : 4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49 = (2 * y + x + 1) ^ 2 := by
      linear_combination (-4) * heq
    rw [e, hd]; ring
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD0 : Dpoly m n = 0 := by
    have : (Dpoly m n : ℚ) = 0 := by rw [cast_Dpoly m n hn0, ← hx, hψ, mul_zero]
    exact_mod_cast this
  obtain ⟨hm49, hn4⟩ := root_bound hn hcop hD0
  have hcell := cell_of_box (by linarith : |m| ≤ 134) (by omega) (by omega)
  rcases of_decide_eq_true hcell with hg | ⟨hD', -⟩
  · exact hg (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  · exact hD' hD0

theorem double_height_gt {x y : ℚ} (h : W.Nonsingular x y) (hy : y ≠ W.negY x y) :
    ht x < ht (W.addX x x (W.slope x x y y)) := by
  obtain ⟨hn, hcop, hx⟩ := num_den_facts x
  have hHx : (ht x : ℤ) = max |x.num| (x.den : ℤ) := by
    simp only [ht, Nat.cast_max, Int.natCast_natAbs]
  generalize x.num = m at hn hcop hx hHx
  generalize ((x.den : ℤ)) = n at hn hcop hx hHx
  have heq := eqn h
  have hψ : 4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49 = (2 * y + x + 1) ^ 2 := by
    linear_combination (-4) * heq
  have hd : 2 * y + x + 1 ≠ 0 := by
    intro h0
    apply hy
    simp only [negY, W_a₁, W_a₃]
    linear_combination h0
  have hψ0 : 4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49 ≠ 0 := by
    rw [hψ]; exact pow_ne_zero 2 hd
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hAq : (Apoly m n : ℚ) = (n : ℚ) ^ 4 * (x ^ 4 + 11 * x ^ 2 - 98 * x + 67) := by
    rw [cast_Apoly m n hn0, ← hx]
  have hDq : (Dpoly m n : ℚ) = (n : ℚ) ^ 4 * (4 * x ^ 3 - 3 * x ^ 2 - 22 * x + 49) := by
    rw [cast_Dpoly m n hn0, ← hx]
  have hDne : Dpoly m n ≠ 0 := by
    intro h0
    have : (Dpoly m n : ℚ) = 0 := by exact_mod_cast h0
    rw [hDq] at this
    exact mul_ne_zero (pow_ne_zero 4 hn0) hψ0 this
  have hx2 : W.addX x x (W.slope x x y y) = (Apoly m n : ℚ) / (Dpoly m n : ℚ) := by
    rw [hAq, hDq, mul_div_mul_left _ _ (pow_ne_zero 4 hn0), eq_div_iff hψ0]
    exact double_x h hy
  obtain ⟨g1, g2⟩ := growth hn hcop hDne _ hx2
  by_contra hcon
  push_neg at hcon
  have hle : (ht (W.addX x x (W.slope x x y y)) : ℤ) ≤ max |m| n := by
    rw [← hHx]; exact_mod_cast hcon
  obtain ⟨hm134, hn48⟩ := box_of_growth hn hle g1 g2
  have hcell := cell_of_box hm134 (by omega) hn48
  rcases of_decide_eq_true hcell with hg | ⟨-, hlt⟩
  · exact hg (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  · rw [← Rat.intCast_div_eq_divInt, ← hx2] at hlt
    have e : ((max m.natAbs n.natAbs : ℕ) : ℤ) = max |m| n := by
      simp only [Nat.cast_max, Int.natCast_natAbs, abs_of_pos hn]
    have h3 : ((max m.natAbs n.natAbs : ℕ) : ℤ) < (ht (W.addX x x (W.slope x x y y)) : ℤ) := by
      exact_mod_cast hlt
    linarith

/-- Duplication strictly increases the height of every rational point `P ≠ O`. -/
theorem no_bounded_double (Q : W.Point) (hQ : Q ≠ 0) : H Q < H (2 • Q) := by
  cases Q with
  | zero => exact absurd rfl hQ
  | @some x y h =>
    rw [two_nsmul]
    have hy := no_two_torsion h
    rw [Point.add_self_of_Y_ne hy]
    exact double_height_gt h hy

/-- **Main theorem.** Every rational torsion point of `E₀` is `O`. -/
theorem torsion_trivial (P : W.Point) (hP : IsOfFinAddOrder P) : P = 0 := by
  classical
  by_contra hne
  have hpos : 0 < addOrderOf P := hP.addOrderOf_pos
  let S : Finset W.Point := (Finset.range (addOrderOf P)).image (fun k => k • P)
  have hmem : ∀ k : ℕ, k • P ∈ S := by
    intro k
    rw [← mod_addOrderOf_nsmul]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hpos))
  have hP1mem : P ∈ S := by simpa using hmem 1
  obtain ⟨Q, hQS, hQmax⟩ := S.exists_max_image H ⟨P, hP1mem⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hQS
  have hP1 : H P ≤ H (k • P) := hQmax P hP1mem
  have hQ0 : k • P ≠ 0 := by
    intro h0
    rw [h0, H_zero] at hP1
    have := one_le_H hne
    omega
  have h2 : H (2 • (k • P)) ≤ H (k • P) := hQmax _ (by rw [smul_smul]; exact hmem _)
  exact absurd h2 (not_le.mpr (no_bounded_double _ hQ0))

/-- `E₀(ℚ)_tors = {O}`. -/
theorem torsion_eq_bot : AddCommGroup.torsion W.Point = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [AddSubgroup.mem_bot]
  exact torsion_trivial P ((AddCommGroup.mem_torsion P).mp hP)

end TrivialTorsion
