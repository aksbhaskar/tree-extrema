import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Candidate proofs of six real inequalities from Sections 1 and 2.
These sources have not yet been built. They do not formalize the graph
transformations, the constructions or either global extremum theorem.
-/

namespace TreeExtrema

/-- A calculus-free estimate for the two increments of t ↦ t ^ b.
For integer eccentricities e < D, the gap hypothesis is automatic. -/
theorem increment_lt_double {e D b : ℝ} (he : 0 < e) (hgap : e + 1 ≤ D)
    (hhalf : D ≤ 2 * e) (hb : 0 < b) :
    (e + 1) ^ b - e ^ b < 2 * ((D + 1) ^ b - D ^ b) := by
  have hD : 0 < D := by linarith
  have he1 : 0 < e + 1 := by linarith
  have hD1 : 0 < D + 1 := by linarith
  have hd : 0 < D ^ b := Real.rpow_pos_of_pos hD b
  have h₁ : (e + 1) * (D * D) ≤ e * ((D + 1) * (D + 1)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hhalf hD.le, he]
  have h₂ : e * (D + 1) < D * D := by
    nlinarith only [mul_le_mul_of_nonneg_right hgap hD1.le]
  have hcross := Real.rpow_le_rpow
    (mul_nonneg he1.le (mul_nonneg hD.le hD.le)) h₁ hb.le
  rw [Real.mul_rpow he1.le (mul_nonneg hD.le hD.le),
      Real.mul_rpow hD.le hD.le,
      Real.mul_rpow he.le (mul_nonneg hD1.le hD1.le),
      Real.mul_rpow hD1.le hD1.le] at hcross
  have hsmall := Real.rpow_lt_rpow (mul_nonneg he.le hD1.le) h₂ hb
  rw [Real.mul_rpow he.le hD1.le, Real.mul_rpow hD.le hD.le] at hsmall
  have hsmaller := mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow he.le (show e < D by linarith) hb) hd
  have hsum : e ^ b * ((D + 1) ^ b + D ^ b) < 2 * (D ^ b * D ^ b) := by
    rw [mul_add, two_mul]
    exact add_lt_add hsmall hsmaller
  have hdelta := sub_pos.mpr
    (Real.rpow_lt_rpow hD.le (show D < D + 1 by linarith) hb)
  have hprod := mul_lt_mul_of_pos_right hsum hdelta
  by_contra h
  have hbad := mul_le_mul_of_nonneg_right (le_of_not_gt h) (mul_pos hd hd).le
  nlinarith only [hcross, hprod, hbad]

/-- Positivity of the lower estimate for the entire leaf move.
The exponent a can be arbitrary in this particular inequality. -/
theorem endpoint_gain {e D a b s : ℝ} (he : 0 < e) (hgap : e + 1 ≤ D)
    (hhalf : D ≤ 2 * e) (hb : 0 < b) (hs : 1 ≤ s) :
    0 < s * ((D + 1) ^ b - (e + 1) ^ b)
      - (1 - (s + 1) ^ a) * (D ^ b - e ^ b) + ((D + 1) ^ b - D ^ b) := by
  have hi := increment_lt_double he hgap hhalf hb
  have hle := Real.rpow_le_rpow (show 0 ≤ e + 1 by linarith)
    (show e + 1 ≤ D + 1 by linarith) hb.le
  have hm := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hle)
  have hp := mul_pos (Real.rpow_pos_of_pos (show 0 < s + 1 by linarith) a)
    (sub_pos.mpr (Real.rpow_lt_rpow he.le (show e < D by linarith) hb))
  nlinarith only [hi, hm, hp]

/-- Transferring one child from the larger degree y to the smaller degree x
strictly reduces the unweighted cost whenever the integer degrees differ by
at least two. The algebra works for real degrees with y > x + 1. -/
theorem balance_transfer {x y a : ℝ} (hx : 0 < x) (hxy : x + 1 < y)
    (ha : a < 0) :
    (x + 1) ^ a + (y - 1) ^ a < x ^ a + y ^ a := by
  have hy : 0 < y := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hprod : x * y < (x + 1) * (y - 1) := by nlinarith only [hxy]
  have hpow := Real.rpow_lt_rpow_of_neg (mul_pos hx hy) hprod ha
  rw [Real.mul_rpow hx1.le hy1.le, Real.mul_rpow hx.le hy.le] at hpow
  have h₁ := Real.rpow_lt_rpow_of_neg hx (show x < x + 1 by linarith) ha
  have h₂ := Real.rpow_lt_rpow_of_neg hx (show x < y - 1 by linarith) ha
  have hpos := mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  by_contra h
  have hbad := mul_le_mul_of_nonneg_left (le_of_not_gt h)
    (Real.rpow_pos_of_pos hx a).le
  nlinarith only [hpow, hpos, hbad]

/-- Uniform drop bound at degree two, also used in the diameter shortcut. -/
theorem drop_quarter {a : ℝ} (ha : a < 0) :
    (2 : ℝ) ^ a - (3 : ℝ) ^ a < 1 / 4 := by
  have h := Real.rpow_lt_rpow_of_neg (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 * 2 by norm_num) ha
  have ht : (0 : ℝ) ≤ 2 := by norm_num
  rw [Real.mul_rpow ht ht] at h
  nlinarith only [h, sq_nonneg (1 - 2 * (2 : ℝ) ^ a)]

/-- Gain from adding one leaf. The degree m is measured before attachment. -/
def marginal (e m a b : ℝ) : ℝ :=
  (e + 1) ^ b - (m ^ a - (m + 1) ^ a) * e ^ b

/-- Adding a leaf at a higher current degree yields a strictly larger gain. -/
theorem marginal_degree {e m a b : ℝ} (he : 0 < e) (hm : 0 < m) (ha : a < 0) :
    marginal e m a b < marginal e (m + 1) a b := by
  have h := balance_transfer hm (show m + 1 < m + 1 + 1 by linarith) ha
  rw [show m + 1 + 1 - 1 = m + 1 by ring] at h
  have hmul := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos he b)
  unfold marginal
  nlinarith only [hmul]

/-- Adding a leaf at a larger integer eccentricity yields a strictly larger gain.
For this step a drop bound of 1/2 suffices. The stronger bound of 1/4 at
degree two is proved separately. -/
theorem marginal_distance {e m a b : ℝ} (he : 1 ≤ e) (hm : 2 ≤ m)
    (ha : a < 0) (hb : 0 < b) :
    marginal e m a b < marginal (e + 1) m a b := by
  have hdrop : m ^ a - (m + 1) ^ a < 1 / 2 := by
    have ht := balance_transfer (show (0 : ℝ) < 1 by norm_num)
      (show 1 + 1 < m + 1 by linarith) ha
    rw [show m + 1 - 1 = m by ring, Real.one_rpow] at ht
    have hle := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 + 1 by norm_num)
      (show 1 + 1 ≤ m by linarith) ha.le
    have hp := Real.rpow_pos_of_pos (show 0 < m + 1 by linarith) a
    linarith only [ht, hle, hp]
  have he0 : 0 < e := by linarith
  have hi := increment_lt_double he0 (le_refl (e + 1))
    (show e + 1 ≤ 2 * e by linarith) hb
  have hg := sub_pos.mpr
    (Real.rpow_lt_rpow he0.le (show e < e + 1 by linarith) hb)
  have hmul := mul_lt_mul_of_pos_right hdrop hg
  unfold marginal
  nlinarith only [hi, hmul]

end TreeExtrema

#print axioms TreeExtrema.increment_lt_double
#print axioms TreeExtrema.endpoint_gain
#print axioms TreeExtrema.balance_transfer
#print axioms TreeExtrema.drop_quarter
#print axioms TreeExtrema.marginal_degree
#print axioms TreeExtrema.marginal_distance
