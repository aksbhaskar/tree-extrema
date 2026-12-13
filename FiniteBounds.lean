import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Sharp bounds for the degree–eccentricity index of trees

The main declarations are `TreeExtrema.problem31` and
`TreeExtrema.problem31_edge` in section 19. The score in section 17
uses Mathlib's degree and eccentricity. The upper formula is in
section 8. The lower formula is in section 11. The two sets of
numerical candidates depend only on the order and maximum degree.

The source uses Lean 4.29.0 and Mathlib v4.29.0. All needed definitions
and proofs beyond Mathlib are in this file. The scope is the two sharp
finite bounds and attainment. Uniqueness and asymptotics are separate.

The question is Problem 3.1 of C. J. Casselgren and M. Masre,
Australasian Journal of Combinatorics 88 (2024), 212–220. The
diameter-increasing move and the upper construction for b ≥ 1 appear
in D. Rupnik Poklukar, arXiv 2612.16448v1, Lemma 3.1 and Theorem 4.6.
-/

/-! ## 1. Real inequalities for exponents and changes in score -/

/-!
Six real inequalities used in Sections 1 and 2.
These estimates will be used in the finite graph theorems below.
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
noncomputable def marginal (e m a b : ℝ) : ℝ :=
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

/-! ## 2. Distances and a move that lengthens the diameter -/

/-!
Distances from the endpoints and center of a longest path.

Root a tree at one endpoint. A vertex is encoded by the word of successive
edge labels on its path from the root, with siblings given distinct labels.
The vertices form a prefix-closed set. A word of length D in that set
specifies the opposite endpoint of a diameter when every distance is ≤ D.

-/

namespace TreeExtrema.Geometry

variable {α : Type} [DecidableEq α]

/-- Length of the longest common prefix. -/
def shared : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: xs, b :: ys => if a = b then shared xs ys + 1 else 0

/-- Go up to the common ancestor, then down to the other word. -/
def dist (x y : List α) : ℕ := x.length + y.length - 2 * shared x y

private theorem sharedBounds (x y : List α) :
    shared x y ≤ x.length ∧ shared x y ≤ y.length := by
  induction x generalizing y with
  | nil => simp [shared]
  | cons a xs ih =>
    cases y with
    | nil => simp [shared]
    | cons b ys =>
      have h := ih ys
      simp only [shared, List.length_cons]
      split <;> omega

private theorem shared_min (x y z : List α) :
    min (shared x z) (shared y z) ≤ shared x y := by
  induction z generalizing x y with
  | nil => cases x <;> cases y <;> simp [shared]
  | cons a zs ih =>
    cases x with
    | nil => simp [shared]
    | cons b xs =>
      cases y with
      | nil => simp [shared]
      | cons c ys =>
        by_cases hb : b = a
        · subst b
          by_cases hc : c = a
          · subst c
            have h := ih xs ys
            simp only [shared, if_true]
            omega
          · simp [shared, hc]
        · simp [shared, hb]

private theorem shared_take (x y : List α) (i : ℕ) :
    shared x (y.take i) = min (shared x y) i := by
  induction i generalizing x y with
  | zero => cases x <;> simp [shared]
  | succ i ih =>
    cases x with
    | nil => simp [shared]
    | cons a xs =>
      cases y with
      | nil => simp [shared]
      | cons b ys =>
        by_cases h : a = b
        · subst a
          simp only [List.take_succ_cons, shared, if_true, ih]
          omega
        · simp [shared, h]

private theorem root_dist (x : List α) : dist x [] = x.length := by
  cases x <;> simp [dist, shared]

/-- The vertex set is closed under prefixes and r is a diameter endpoint
opposite the empty word. No eccentricities are assumed. -/
structure Diametral (V : List α → Prop) (r : List α) : Prop where
  last : V r
  prefixes : ∀ x, V x → ∀ i, V (x.take i)
  bound : ∀ x, V x → ∀ y, V y → dist x y ≤ r.length

def IsEccentricity (V : List α → Prop) (x : List α) (e : ℕ) : Prop :=
  V x ∧ (∀ y, V y → dist x y ≤ e) ∧ ∃ y, V y ∧ dist x y = e

variable {V : List α → Prop} {r x : List α}

/-- An endpoint of the fixed diameter realizes the greatest distance,
even when the two vertices project to the same spine position. -/
theorem eccentricity_eq (T : Diametral V r) (hx : V x) :
    IsEccentricity V x (max (dist x []) (dist x r)) := by
  have hroot : V [] := by simpa using T.prefixes r T.last 0
  refine ⟨hx, ?_, ?_⟩
  · intro y hy
    have hlen := T.bound y hy [] hroot
    have hr := T.bound y hy r T.last
    have hh := shared_min x y r
    rw [root_dist] at hlen ⊢
    unfold dist at hr ⊢
    omega
  · rcases Nat.le_total (dist x []) (dist x r) with h | h
    · exact ⟨r, T.last, by omega⟩
    · exact ⟨[], hroot, by omega⟩

/-- For either parity of the diameter, eccentricity equals the radius plus
the distance to the nearer middle vertex. For even diameter these coincide. -/
theorem center_level_eq (T : Diametral V r) (hx : V x) (h δ : ℕ)
    (hD : r.length = 2 * h + δ) (hδ : δ ≤ 1) :
    IsEccentricity V x (h + δ + min (dist x (r.take h)) (dist x (r.take (h + δ)))) := by
  have hmax := eccentricity_eq T hx
  have hval : max (dist x []) (dist x r) =
      h + δ + min (dist x (r.take h)) (dist x (r.take (h + δ))) := by
    have hb := sharedBounds x r
    rw [root_dist]
    unfold dist
    rw [shared_take, shared_take, List.length_take, List.length_take]
    omega
  rw [← hval]
  exact hmax

/-- A vertex outside the spine, with a nonempty family of leaf children.
The last condition says that a child is not a proper prefix of any vertex. -/
structure LeafBranch (V : List α → Prop) (r x : List α) : Prop where
  off : shared x r < x.length
  child : ∃ a, V (x ++ [a])
  terminal : ∀ a, V (x ++ [a]) → ∀ y, V y → ∀ i, y.take i = x ++ [a] → y = x ++ [a]

/-- All vertices except the immediate children of x. -/
def kept (V : List α → Prop) (x y : List α) : Prop :=
  V y ∧ ∀ a, y ≠ x ++ [a]

/-- Detach the leaf children of x and give them to the far endpoint r. -/
def moved (V : List α → Prop) (r x y : List α) : Prop :=
  kept V x y ∨ ∃ a, V (x ++ [a]) ∧ y = r ++ [a]

private theorem symmetric (u v : List α) : shared u v = shared v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [shared]
  | cons a us ih =>
    cases v with
    | nil => simp [shared]
    | cons b vs =>
      by_cases h : a = b
      · subst b; simp [shared, ih vs]
      · simp [shared, h, Ne.symm h]

private theorem shared_append (u v : List α) : shared u (u ++ v) = u.length := by
  induction u with
  | nil => simp [shared]
  | cons a us ih => simp [shared, ih]

private theorem dist_swap (u v : List α) : dist u v = dist v u := by
  unfold dist
  rw [symmetric, Nat.add_comm]

private theorem child_dist (v : List α) (a : α) : dist v (v ++ [a]) = 1 := by
  unfold dist
  rw [shared_append, List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem child_bound (u v : List α) (a : α) :
    dist u (v ++ [a]) ≤ dist u v + 1 := by
  have h := shared_take u (v ++ [a]) v.length
  rw [List.take_left] at h
  unfold dist
  rw [List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem old_length (T : Diametral V r) {u : List α} (hu : V u) :
    u.length ≤ r.length := by
  have hroot : V [] := by simpa using T.prefixes r T.last 0
  have h := T.bound u hu [] hroot
  rwa [root_dist] at h

omit [DecidableEq α] in
private theorem maximal_word {P : List α → Prop} (n : ℕ)
    (hn : ∀ u, P u → u.length ≤ n) (hex : ∃ u, P u) :
    ∃ u, P u ∧ ∀ v, P v → v.length ≤ u.length := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, hu, ?_⟩
    intro v hv
    have h := hn v hv
    omega
  | succ n ih =>
    by_cases h : ∃ u, P u ∧ u.length = n+1
    · obtain ⟨u, hu, he⟩ := h
      exact ⟨u, hu, fun v hv => he.symm ▸ hn v hv⟩
    · apply ih
      intro v hv
      have hk := hn v hv
      have hne : v.length ≠ n+1 := fun e => h ⟨v, hv, e⟩
      omega

/-- Whenever some off-spine vertex has children, a branch suitable for the
move exists. The maximum depth can be chosen without an enumeration. -/
theorem leaf_branch_exists (T : Diametral V r)
    (bad : ∃ u, V u ∧ shared u r < u.length ∧ ∃ a, V (u ++ [a])) :
    ∃ u, V u ∧ LeafBranch V r u := by
  let P := fun u : List α => V u ∧ shared u r < u.length ∧ ∃ a, V (u ++ [a])
  obtain ⟨u, ⟨hu, ho, hc⟩, hm⟩ :=
    maximal_word (P := P) r.length (fun _ hv => old_length T hv.1) bad
  refine ⟨u, hu, ho, hc, ?_⟩
  intro a ha v hv i hi
  by_cases h : v.length ≤ i
  · rwa [List.take_of_length_le h] at hi
  · have hil : i < v.length := by omega
    have hdesc := T.prefixes _ hv (i+1)
    rw [List.take_succ_eq_append_getElem hil, hi] at hdesc
    have hp := shared_take r (u ++ [a]) u.length
    rw [List.take_left, symmetric r u, symmetric r (u ++ [a])] at hp
    have hlong : shared (u ++ [a]) r < (u ++ [a]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    have hcontra := hm (u ++ [a]) ⟨ha, hlong, _, hdesc⟩
    rw [List.length_append, List.length_singleton] at hcontra
    omega

private theorem branch_length (T : Diametral V r) (B : LeafBranch V r x) :
    x.length < r.length := by
  obtain ⟨a, ha⟩ := B.child
  have h := old_length T ha
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  omega

private theorem end_kept (T : Diametral V r) (B : LeafBranch V r x) : kept V x r := by
  refine ⟨T.last, ?_⟩
  intro a h
  have ho := B.off
  rw [h, shared_append] at ho
  exact (Nat.lt_irrefl _) ho

/-- A kept word retains its name. A moved child retains its last label. -/
def follows (V : List α → Prop) (r x u v : List α) : Prop :=
  (kept V x u ∧ v = u) ∨ ∃ a, V (x ++ [a]) ∧ u = x ++ [a] ∧ v = r ++ [a]

/-- Every old vertex has exactly one image and every new vertex has exactly
one preimage. This proves preservation of order for finite vertex sets. -/
theorem move_bijection (T : Diametral V r) (x : List α) :
    (∀ u, V u → ∃ v, moved V r x v ∧ follows V r x u v ∧
      ∀ w, follows V r x u w → w = v) ∧
    (∀ v, moved V r x v → ∃ u, V u ∧ follows V r x u v ∧
      ∀ w, follows V r x w v → w = u) := by
  have fresh : ∀ a, ¬ V (r ++ [a]) := by
    intro a ha
    have h := old_length T ha
    rw [List.length_append, List.length_singleton] at h
    omega
  constructor
  · intro u hu
    by_cases h : ∃ a, u = x ++ [a]
    · obtain ⟨a, rfl⟩ := h
      refine ⟨r ++ [a], Or.inr ⟨a, hu, rfl⟩, Or.inr ⟨a, hu, rfl, rfl⟩, ?_⟩
      rintro w (⟨hk, _⟩ | ⟨b, _, hb, hw⟩)
      · exact (hk.2 a rfl).elim
      · have he := (List.append_singleton_inj.mp hb).2
        rwa [he]
    · have hk : kept V x u := ⟨hu, fun a e => h ⟨a, e⟩⟩
      refine ⟨u, Or.inl hk, Or.inl ⟨hk, rfl⟩, ?_⟩
      rintro w (⟨_, hw⟩ | ⟨b, _, hb, _⟩)
      · exact hw
      · exact (h ⟨b, hb⟩).elim
  · rintro v (hv | ⟨a, ha, rfl⟩)
    · refine ⟨v, hv.1, Or.inl ⟨hv, rfl⟩, ?_⟩
      rintro w (⟨_, hw⟩ | ⟨b, _, _, hb⟩)
      · exact hw.symm
      · exact (fresh b (hb ▸ hv.1)).elim
    · refine ⟨x ++ [a], ha, Or.inr ⟨a, ha, rfl, rfl⟩, ?_⟩
      rintro w (⟨hw, he⟩ | ⟨b, _, hw, he⟩)
      · exact (fresh a (he.symm ▸ hw.1)).elim
      · have heq := (List.append_singleton_inj.mp he).2
        rwa [heq]

private theorem prefix_kept (T : Diametral V r) (B : LeafBranch V r x)
    {u : List α} (hu : kept V x u) (i : ℕ) : kept V x (u.take i) := by
  have hm := T.prefixes u hu.1 i
  refine ⟨hm, ?_⟩
  intro a h
  rw [h] at hm
  exact hu.2 a (B.terminal a hm u hu.1 i h)

/-- The operation produces another prefix-closed tree. Each new leaf is the
opposite endpoint of a diameter whose length has increased by exactly one. -/
theorem moved_diameter (T : Diametral V r) (B : LeafBranch V r x)
    {a : α} (ha : V (x ++ [a])) : Diametral (moved V r x) (r ++ [a]) := by
  have hend := end_kept T B
  refine ⟨Or.inr ⟨a, ha, rfl⟩, ?_, ?_⟩
  · intro y hy i
    rcases hy with h | ⟨b, hb, rfl⟩
    · exact Or.inl (prefix_kept T B h i)
    · by_cases hi : i ≤ r.length
      · rw [List.take_append_of_le_length hi]
        exact Or.inl (prefix_kept T B hend i)
      · rw [List.take_of_length_le (by simp; omega)]
        exact Or.inr ⟨b, hb, rfl⟩
  · intro u hu v hv
    simp only [List.length_append, List.length_cons, List.length_nil]
    rcases hu with h | ⟨b, _, rfl⟩
    · rcases hv with k | ⟨c, _, rfl⟩
      · exact Nat.le.step (T.bound _ h.1 _ k.1)
      · exact Nat.le_trans (child_bound u r c) (Nat.add_le_add_right (T.bound _ h.1 _ T.last) 1)
    · rcases hv with k | ⟨c, _, rfl⟩
      · rw [dist_swap]
        exact Nat.le_trans (child_bound v r b) (Nat.add_le_add_right (T.bound _ k.1 _ T.last) 1)
      · have h := child_bound (r ++ [b]) r c
        rw [dist_swap (r ++ [b]) r, child_dist] at h
        have hl := branch_length T B
        omega

/-- Exactly the same set of child labels is transferred. The receiver had
no children, the donor loses all of its children, and other labels persist. -/
theorem child_exchange (T : Diametral V r) (B : LeafBranch V r x) (a : α) :
    ¬ V (r ++ [a]) ∧ ¬ moved V r x (x ++ [a]) ∧
    (moved V r x (r ++ [a]) ↔ V (x ++ [a])) ∧
    ∀ u, u ≠ x → u ≠ r → (moved V r x (u ++ [a]) ↔ V (u ++ [a])) := by
  have hx : x ≠ r := by
    intro h
    have hl := branch_length T B
    rw [h] at hl
    omega
  have hr : ¬ V (r ++ [a]) := by
    intro h
    have hl := old_length T h
    simp only [List.length_append,List.length_singleton] at hl
    omega
  refine ⟨hr, ?_, ?_, ?_⟩
  · rintro (h | ⟨b, _, h⟩)
    · exact h.2 a rfl
    · exact hx (List.append_singleton_inj.mp h).1
  · constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact (hr h.1).elim
      · have he := (List.append_singleton_inj.mp h).2
        rwa [he]
    · exact fun h => Or.inr ⟨a, h, rfl⟩
  · intro u hu hur
    constructor
    · rintro (h | ⟨b, _, h⟩)
      · exact h.1
      · exact (hur (List.append_singleton_inj.mp h).1).elim
    · exact fun h => Or.inl ⟨h, fun _ e => hu (List.append_singleton_inj.mp e).1⟩

private theorem ecc_unique {u : List α} {e f : ℕ}
    (he : IsEccentricity V u e) (hf : IsEccentricity V u f) : e = f := by
  obtain ⟨v, hv, hv'⟩ := he.2.2
  obtain ⟨w, hw, hw'⟩ := hf.2.2
  have h1 := hf.2.1 v hv
  have h2 := he.2.1 w hw
  omega

/-- All unmoved vertices retain or increase their eccentricities. -/
theorem retained_nondecrease (T : Diametral V r) (B : LeafBranch V r x)
    {y : List α} {e f : ℕ} (he : IsEccentricity V y e)
    (hf : IsEccentricity (moved V r x) y f) : e ≤ f := by
  have hroot : moved V r x [] :=
    Or.inl ⟨by simpa using T.prefixes r T.last 0, by simp⟩
  have h1 := hf.2.1 [] hroot
  have h2 := hf.2.1 r (Or.inl (end_kept T B))
  rw [ecc_unique he (eccentricity_eq T he.1)]
  omega

/-- Old leaf eccentricity is one more than the donor's. The hypotheses of
the increment inequality follow from the diameter conditions alone. -/
theorem branch_eccentricity (T : Diametral V r) (B : LeafBranch V r x)
    {a : α} (ha : V (x ++ [a])) {e : ℕ} (he : IsEccentricity V x e) :
    IsEccentricity V (x ++ [a]) (e + 1) ∧
    0 < e ∧ e + 1 ≤ r.length ∧ r.length ≤ 2 * e := by
  have hm := eccentricity_eq T ha
  have ho := B.off
  have h := shared_take r (x ++ [a]) x.length
  rw [List.take_left, symmetric r x, symmetric r (x ++ [a])] at h
  have heq := ecc_unique he (eccentricity_eq T he.1)
  rw [root_dist] at heq
  unfold dist at heq
  have hc : max (dist (x ++ [a]) []) (dist (x ++ [a]) r) = e + 1 := by
    rw [root_dist]
    unfold dist
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hc] at hm
  refine ⟨hm, ?_⟩
  obtain ⟨v, hv, hd⟩ := hm.2.2
  have hb := T.bound _ ha _ hv
  omega

/-- The receiver's eccentricity stays at D. The unmoved root and every
transferred leaf have eccentricity D+1 after the move. -/
theorem endpoint_eccentricities (T : Diametral V r) (B : LeafBranch V r x)
    {a : α} (ha : V (x ++ [a])) :
    IsEccentricity (moved V r x) r r.length ∧
    IsEccentricity (moved V r x) [] (r.length + 1) ∧
    IsEccentricity (moved V r x) (r ++ [a]) (r.length + 1) := by
  have T' := moved_diameter T B ha
  have hroot : moved V r x [] := by simpa using T'.prefixes _ T'.last 0
  have hr := eccentricity_eq T' (Or.inl (end_kept T B))
  have hl := branch_length T B
  rw [root_dist, child_dist, Nat.max_eq_left (by omega)] at hr
  have hn : (r ++ [a]).length = r.length + 1 := by simp
  refine ⟨hr, ⟨hroot, ?_, ?_⟩, ⟨T'.last, ?_, ?_⟩⟩
  · intro y hy
    rw [← hn]
    exact T'.bound _ hroot _ hy
  · exact ⟨_, T'.last, by rw [dist_swap, root_dist, hn]⟩
  · intro y hy
    rw [← hn]
    exact T'.bound _ T'.last _ hy
  · exact ⟨[], hroot, by rw [root_dist, hn]⟩

end TreeExtrema.Geometry

/-! ## 3. Extrema for bounded lists of child counts -/

/-!
Finite allocation bounds for the degree–eccentricity index.

The first theorem compares all bounded lists of leaf counts on an ordered
spine. The second compares arbitrary child counts with the balanced ones.
The hypotheses here are numerical. Sections 5–8 and 9–13 supply the graph arguments.
-/

namespace TreeExtrema
namespace Allocation

noncomputable section

/-- A spine vertex of eccentricity e and the t extra leaves attached to it. -/
def site (a b : ℝ) (e t : ℕ) : ℝ :=
  ((t : ℝ) + 2) ^ a * (e : ℝ) ^ b + (t : ℝ) * ((e : ℝ) + 1) ^ b

private lemma site_step (a b : ℝ) (e t : ℕ) :
    site a b e (t + 1) = site a b e t + marginal e ((t : ℝ) + 2) a b := by
  unfold site marginal
  rw [Nat.cast_add, Nat.cast_one, show (t : ℝ) + 1 + 2 = (t : ℝ) + 2 + 1 by ring]
  ring

private lemma marginal_le {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {e d t u : ℕ} (he : 1 ≤ e) (hed : e ≤ d) (htu : t ≤ u) :
    marginal e ((t : ℝ) + 2) a b ≤ marginal d ((u : ℝ) + 2) a b := by
  have he' : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  apply le_trans (b := marginal e ((u : ℝ) + 2) a b)
  · induction u, htu using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h := marginal_degree (e := (e : ℝ)) (m := (j : ℝ) + 2) (b := b)
        (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j]) ha
      rw [Nat.cast_succ, show (j : ℝ) + 1 + 2 = (j : ℝ) + 2 + 1 by ring]
      exact le_trans ih h.le
  · induction d, hed using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans he hj)
      have h := marginal_distance (m := (u : ℝ) + 2) hj'
        (by linarith [Nat.cast_nonneg (α := ℝ) u]) ha hb
      rw [Nat.cast_succ]
      exact le_trans ih h.le

/-- Compare equally long blocks of successive leaf additions. -/
private lemma block_le {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {e d t u : ℕ} (he : 1 ≤ e) (hed : e ≤ d) (htu : t ≤ u) (r : ℕ) :
    site a b e (t + r) - site a b e t ≤ site a b d (u + r) - site a b d u := by
  induction r with
  | zero => simp
  | succ r ih =>
    change site a b e ((t + r) + 1) - site a b e t ≤
      site a b d ((u + r) + 1) - site a b d u
    rw [site_step, site_step]
    have h := marginal_le ha hb he hed (Nat.add_le_add_right htu r)
    linarith only [h, ih]

/-- Filling the earlier position first never loses value, regardless of the
initial order of the two leaf counts. The donor is left with at most p leaves. -/
theorem merge_sites {a b : ℝ} (ha : a < 0) (hb : 0 < b) {e d p q c : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e) (hp : p ≤ c) (hq : q ≤ c) :
    site a b e p + site a b d q ≤
      site a b e (min c (p + q)) + site a b d (p + q - c) := by
  have rem : p + q - c ≤ p := by omega
  have h := block_le ha hb hd hde rem (min q (c - p))
  rw [show p + q - c + min q (c - p) = q by omega,
      show p + min q (c - p) = min c (p + q) by omega] at h
  linarith only [h]

/-- Internal eccentricities in nonincreasing order, all at least one. -/
def ordered : List ℕ → Prop
  | [] => True
  | e :: es => 1 ≤ e ∧ (∀ d ∈ es, d ≤ e) ∧ ordered es

/-- Fill each position up to capacity c before going on to the next. -/
def packed (a b : ℝ) (c : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | e :: es, k => site a b e (min c k) + packed a b c es (k - c)

private lemma fill_front {a b : ℝ} (ha : a < 0) (hb : 0 < b) {c e p k : ℕ}
    {es : List ℕ} (hs : ordered (e :: es)) (hp : p ≤ c) :
    site a b e p + packed a b c es k ≤ packed a b c (e :: es) (p + k) := by
  induction es generalizing e p k with
  | nil =>
    have hstep : site a b e p ≤ site a b e (min c (p + k)) := by
      have hpos : ∀ t : ℕ, 0 ≤ marginal e ((t : ℝ) + 2) a b := by
        intro t
        have he : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hs.1
        have htm : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
        have hle := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num) htm ha.le
        rw [Real.one_rpow] at hle
        have hplus := Real.rpow_pos_of_pos (show 0 < (t : ℝ) + 2 + 1 by linarith) a
        have he0 : 0 ≤ (e : ℝ) := by linarith
        have hpow := Real.rpow_le_rpow he0 (show (e : ℝ) ≤ e + 1 by linarith) hb.le
        have hm := mul_le_mul_of_nonneg_right
          (show ((t : ℝ) + 2) ^ a - ((t : ℝ) + 2 + 1) ^ a ≤ 1 by linarith)
          (Real.rpow_nonneg he0 b)
        unfold marginal
        linarith only [hpow, hm]
      have hinc : ∀ u : ℕ, p ≤ u → site a b e p ≤ site a b e u := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih =>
          rw [site_step]
          linarith only [ih, hpos j]
      exact hinc _ (by omega)
    simpa only [packed, add_zero] using hstep
  | cons d ds ih =>
    have h := merge_sites ha hb hs.2.2.1 (hs.2.1 d (by simp)) hp (min_le_left c k)
    rw [show min c (p + min c k) = min c (p + k) by omega] at h
    have hj := ih (e := d) (p := p + min c k - c) (k := k - c)
      hs.2.2 (by omega)
    rw [show p + min c k - c + (k - c) = p + k - c by omega] at hj
    simp only [packed] at hj ⊢
    linarith only [h, hj]

/-- For any finite list of sites ordered by eccentricity, greedy filling
dominates every allocation of the same total number of extra leaves. -/
theorem packed_upper {a b : ℝ} (ha : a < 0) (hb : 0 < b) (c : ℕ)
    (xs : List (ℕ × ℕ)) (hs : ordered (xs.map Prod.fst))
    (hc : ∀ x ∈ xs, x.2 ≤ c) :
    (xs.map (fun x => site a b x.1 x.2)).sum ≤
      packed a b c (xs.map Prod.fst) (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have tail := ih hs.2.2 (by intro y hy; exact hc y (List.mem_cons_of_mem _ hy))
    have front := fill_front ha hb (k := (xs.map Prod.snd).sum) hs (hc x (by simp))
    linarith only [tail, front]

/-- The numerical upper bound can be attained by an allocation with exactly
the specified budget. When there are at least c units, the first site is full. -/
theorem packed_attained (a b : ℝ) (c k : ℕ) (es : List ℕ) (hk : k ≤ es.length * c) :
    ∃ xs : List (ℕ × ℕ), xs.map Prod.fst = es ∧ (xs.map Prod.snd).sum = k ∧
      (∀ x ∈ xs, x.2 ≤ c) ∧
      (c ≤ k → es ≠ [] → ∃ e, (e,c) ∈ xs) ∧
      (xs.map (fun x => site a b x.1 x.2)).sum = packed a b c es k := by
  induction es generalizing k with
  | nil =>
    simp only [List.length_nil, zero_mul] at hk
    have : k = 0 := by omega
    exact ⟨[], by simp [packed, this]⟩
  | cons e es ih =>
    rw [List.length_cons, Nat.succ_mul] at hk
    obtain ⟨ys, he, hy, hc, _, hv⟩ := ih (k - c) (by omega)
    refine ⟨(e, min c k) :: ys, ?_, ?_, ?_, ?_, ?_⟩
    · simp [he]
    · simp only [List.map_cons, List.sum_cons, hy]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst x
        exact min_le_left _ _
      · exact hc _ h
    · intro hck _
      exact ⟨e, by simp [min_eq_left hck]⟩
    · simp only [List.map_cons, List.sum_cons, hv, packed]

/-- A noncentral vertex with k children has degree k+1. This also covers
either endpoint of the central edge when the diameter is odd. -/
def weight (a : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ a

def slope (a : ℝ) (k : ℕ) : ℝ := weight a (k+1) - weight a k

private lemma slope_le {a : ℝ} (ha : a < 0) {p q : ℕ} (hpq : p ≤ q) :
    slope a p ≤ slope a q := by
  rcases hpq.eq_or_lt with h | h
  · subst q; exact le_rfl
  have h' : (p : ℝ) < (q : ℝ) := by exact_mod_cast h
  have hi := balance_transfer (x := (p : ℝ) + 1) (y := (q : ℝ) + 1 + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by linarith) ha
  rw [show (q : ℝ) + 1 + 1 - 1 = q + 1 by ring] at hi
  unfold slope weight
  simp only [Nat.cast_add, Nat.cast_one]
  linarith only [hi]

private lemma supporting_line {a : ℝ} (ha : a < 0) (q t : ℕ) :
    weight a q + ((t : ℝ) - q) * slope a q ≤ weight a t := by
  rcases le_total q t with h | h
  · induction t, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hstep := slope_le ha hj
      change slope a q ≤ weight a (j+1) - weight a j at hstep
      rw [Nat.cast_succ]
      linarith only [hstep, ih]
  · have aux : ∀ j : ℕ, t ≤ j → j ≤ q →
        weight a j ≤ weight a t + ((j : ℝ) - t) * slope a q := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro; simp
      | succ j _ ih =>
        intro hlast
        have hjq : j ≤ q := by omega
        have hstep := slope_le ha hjq
        change weight a (j+1) - weight a j ≤ slope a q at hstep
        rw [Nat.cast_succ]
        linarith only [hstep, ih hjq]
    linarith only [aux q h le_rfl]

private lemma sum_support {a : ℝ} (ha : a < 0) (q : ℕ) (xs : List ℕ) :
    (xs.length : ℝ) * weight a q + ((xs.sum : ℝ) - (xs.length : ℝ) * q) * slope a q ≤
      (xs.map (weight a)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, supporting_line ha q x]

/-- Balancing any number of child counts minimizes the sum at that level.
For a marked level, take xs to be just the free counts after the mark. -/
theorem balanced_lower {a : ℝ} (ha : a < 0) (xs : List ℕ) (q r : ℕ)
    (hs : xs.sum = xs.length * q + r) (hr : r ≤ xs.length) :
    ((xs.length - r : ℕ) : ℝ) * weight a q + (r : ℝ) * weight a (q+1) ≤
      (xs.map (weight a)).sum := by
  have h := sum_support ha q xs
  rw [hs, Nat.cast_add, Nat.cast_mul] at h
  rw [Nat.cast_sub hr]
  unfold slope at h
  linarith only [h]

/-- Realize the balanced cost with m entries, exactly r of which are q+1. -/
theorem balanced_attained (a : ℝ) (m q r : ℕ) (hr : r ≤ m) :
    ∃ xs : List ℕ, xs.length = m ∧ xs.sum = m * q + r ∧
      (∀ k ∈ xs, k = q ∨ k = q + 1) ∧
      (xs.map (weight a)).sum =
        ((m - r : ℕ) : ℝ) * weight a q + (r : ℝ) * weight a (q+1) := by
  refine ⟨List.replicate (m-r) q ++ List.replicate r (q+1), ?_, ?_, ?_, ?_⟩
  · simp [Nat.sub_add_cancel hr]
  · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    rw [Nat.mul_add r, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr]
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact Or.inl (List.mem_replicate.mp h).2
    · exact Or.inr (List.mem_replicate.mp h).2
  · simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul]

end
end Allocation
end TreeExtrema

/-! ## 4. A strict inequality for the affected terms -/

/-!
Link the diameter argument to the strict real inequality for moving leaves.
The score is split into a block for the donor, the two diameter endpoints
and the s leaves, and a list for the remaining unchanged-degree vertices.
-/

namespace TreeExtrema.LeafEvaluation

open TreeExtrema.Geometry

noncomputable section

variable {α : Type} [DecidableEq α]
variable {V : List α → Prop} {r x : List α}

def rest (a b : ℝ) (d e : List α → ℕ) (us : List (List α)) : ℝ :=
  (us.map (fun u => (d u : ℝ) ^ a * (e u : ℝ) ^ b)).sum

/-- For any common list of vertices with unchanged degrees and recorded
eccentricities, the total contribution cannot decrease. -/
theorem rest_le (T : Diametral V r) (B : LeafBranch V r x)
    (a : ℝ) {b : ℝ} (hb : 0 < b)
    (d e f : List α → ℕ) (us : List (List α))
    (hu : ∀ u ∈ us, IsEccentricity V u (e u) ∧ IsEccentricity (moved V r x) u (f u)) :
    rest a b d e us ≤ rest a b d f us := by
  unfold rest
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    obtain ⟨he, hf⟩ := hu u (by simp)
    have h := retained_nondecrease T B he hf
    have hr : (e u : ℝ) ≤ (f u : ℝ) := by exact_mod_cast h
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hr hb.le
    have hd := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (d u)) a
    have ht := ih (by intro v hv; exact hu v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hd) ht

/-- The donor has degree s+1, and the two endpoints each have degree one. -/
def oldBlock (a b : ℝ) (D e s : ℕ) : ℝ :=
    ((s : ℝ) + 1) ^ a * (e : ℝ) ^ b + 2 * (D : ℝ) ^ b +
      (s : ℝ) * ((e : ℝ) + 1) ^ b

/-- After the move, the donor is a leaf, the receiving endpoint has degree
s+1 and the other endpoint joins the new leaves at eccentricity D+1. -/
def newBlock (a b : ℝ) (D f s : ℕ) : ℝ :=
    (f : ℝ) ^ b + ((s : ℝ) + 1) ^ a * (D : ℝ) ^ b +
      ((s : ℝ) + 1) * ((D : ℝ) + 1) ^ b

/-- The exact block comparison plus all remaining terms. Here s is a
positive leaf count. The caller supplies the decomposition into these
terms, including the unchanged degree map for the rest of the tree. -/
theorem leaf_move_strict (T : Diametral V r) (B : LeafBranch V r x)
    (a : ℝ) {b : ℝ} (hb : 0 < b)
    {s E F : ℕ} (hs : 1 ≤ s)
    (he : IsEccentricity V x E) (hf : IsEccentricity (moved V r x) x F)
    (d e f : List α → ℕ) (us : List (List α))
    (hu : ∀ u ∈ us, IsEccentricity V u (e u) ∧ IsEccentricity (moved V r x) u (f u)) :
    oldBlock a b r.length E s + rest a b d e us <
    newBlock a b r.length F s + rest a b d f us := by
  obtain ⟨i, hi⟩ := B.child
  obtain ⟨_, he0, hgap, hhalf⟩ := branch_eccentricity T B hi he
  have hg := endpoint_gain (a := a) (e := (E : ℝ)) (D := (r.length : ℝ)) (s := (s : ℝ))
    (by exact_mod_cast he0) (by exact_mod_cast hgap) (by exact_mod_cast hhalf)
    hb (by exact_mod_cast hs)
  have hEF : (E : ℝ) ≤ (F : ℝ) := by exact_mod_cast retained_nondecrease T B he hf
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hEF hb.le
  have hrest := rest_le T B a hb d e f us hu
  unfold oldBlock newBlock
  linarith only [hg, hpow, hrest]

end
end TreeExtrema.LeafEvaluation

/-! ## 5. Reduction of an arbitrary tree to a caterpillar -/

/-!
A finite tree rooted at a diameter endpoint, represented by its words.
The score sums the actual degree and eccentricity weights over the whole
vertex set. Leaf moves need no assumption about a score decomposition.
-/
namespace TreeExtrema.Reduction

open Geometry LeafEvaluation
noncomputable section
variable {α : Type} [DecidableEq α]

def vertices (A : Finset (List α)) (u : List α) : Prop := u ∈ A

def ecc (r u : List α) := max (Geometry.dist u []) (Geometry.dist u r)

def leaves (z : List α) (J : Finset α) : Finset (List α) :=
  J.image (fun i => z ++ [i])

def others (K : Finset (List α)) (x r : List α) :=
  ((K.erase []).erase x).erase r

structure Core (K : Finset (List α)) (x r : List α) : Prop where
  zero : [] ∈ K
  donor : x ∈ K
  endpt : r ∈ K
  hx : x ≠ []
  hr : r ≠ []
  diff : r ≠ x

variable {A K : Finset (List α)} {x r u z : List α} {J : Finset α}

private theorem same_ecc {V : List α → Prop} {m : ℕ}
    (T : Diametral V r) (h : IsEccentricity V u m) :
    ecc r u = m := by
  have h' : IsEccentricity V u (ecc r u) := eccentricity_eq T h.1
  obtain ⟨v, hv, he⟩ := h.2.2
  obtain ⟨w, hw, hf⟩ := h'.2.2
  have h1 := h.2.1 w hw
  have h2 := h'.2.1 v hv
  omega

private theorem zero_dist (u : List α) :
    Geometry.dist u [] = u.length := by
  cases u <;> simp [Geometry.dist, shared]

private theorem longest (T : Diametral (vertices A) r) (hu : u ∈ A) :
    u.length ≤ r.length := by
  have hz : vertices A [] := by simpa using T.prefixes _ T.last 0
  have h := T.bound _ hu _ hz
  rwa [zero_dist] at h

private theorem old_ends (T : Diametral (vertices A) r) :
    ecc r r = r.length ∧ ecc r [] = r.length := by
  have hz : vertices A [] := by simpa using T.prefixes _ T.last 0
  constructor
  · exact same_ecc T ⟨T.last, T.bound _ T.last, [], hz, zero_dist _⟩
  · exact same_ecc T ⟨hz, T.bound _ hz, r, T.last, by simp [Geometry.dist, shared]⟩

private theorem leaves_card (z : List α) (J : Finset α) :
    (leaves z J).card = J.card :=
  Finset.card_image_of_injective J fun _ _ h => (List.append_singleton_inj.mp h).2

private theorem breakdown (c : Core K x r)
    (h : A = K ∪ leaves z J) (hd : Disjoint K (leaves z J))
    (f : List α → ℝ) (v : ℝ) (hv : ∀ i ∈ J, f (z ++ [i]) = v) :
    ∑ u ∈ A, f u = f x + f r + f [] + (J.card : ℝ)*v +
      ∑ u ∈ others K x r, f u := by
  have hs : ∑ u ∈ leaves z J, f u = (J.card : ℝ)*v := by
    unfold leaves
    rw [Finset.sum_image (fun _ _ _ _ he => (List.append_singleton_inj.mp he).2)]
    calc
      _ = ∑ _i ∈ J, v := Finset.sum_congr rfl hv
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hx := Finset.mem_erase.mpr ⟨c.hx,c.donor⟩
  have hr := Finset.mem_erase.mpr ⟨c.diff, Finset.mem_erase.mpr ⟨c.hr,c.endpt⟩⟩
  rw [h, Finset.sum_union hd, hs, ← Finset.sum_erase_add K f c.zero,
      ← Finset.sum_erase_add _ f hx, ← Finset.sum_erase_add _ f hr]
  unfold others
  ring

variable [Fintype α]

def labels (A : Finset (List α)) (u : List α) : Finset α :=
  Finset.univ.filter (fun i => u ++ [i] ∈ A)

def degree (A : Finset (List α)) (u : List α) :=
  (labels A u).card + if u = [] then 0 else 1

def term (a b : ℝ) (A : Finset (List α)) (r u : List α) : ℝ :=
  (degree A u : ℝ) ^ a * (ecc r u : ℝ) ^ b

def index (a b : ℝ) (A : Finset (List α)) (r : List α) : ℝ :=
  ∑ u ∈ A, term a b A r u

@[simp] theorem label {i : α} : i ∈ labels A u ↔ u ++ [i] ∈ A := by
  simp [labels]

private theorem no_children (hu : u ≠ [])
    (h : ∀ i, u ++ [i] ∉ A) : degree A u = 1 := by
  have hz : labels A u = ∅ := by ext; simp [h]
  simp [degree, hu, hz]

private theorem end_degree (T : Diametral (vertices A) r) (hr : r ≠ []) :
    degree A r = 1 := by
  apply no_children hr
  intro i hi
  have h := longest T hi
  simp at h

private theorem zero_degree (T : Diametral (vertices A) r) (hr : r ≠ []) :
    degree A [] = 1 := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons j rs =>
    have h : labels A [] = {j} := by
      ext i
      rw [label, Finset.mem_singleton]
      constructor
      · intro hi
        have hb := T.bound _ hi _ T.last
        by_contra hh
        simp [Geometry.dist, shared, hh] at hb
      · rintro rfl
        simpa [vertices] using T.prefixes _ T.last 1
    simp [degree, h]

def retained (A : Finset (List α)) (x : List α) :=
  A \ leaves x (labels A x)

def transfer (A : Finset (List α)) (r x : List α) :=
  retained A x ∪ leaves r (labels A x)

private theorem retained_iff : u ∈ retained A x ↔ kept (vertices A) x u := by
  rw [retained, Finset.mem_sdiff]
  constructor
  · rintro ⟨hu, hn⟩
    refine ⟨hu, ?_⟩
    rintro i rfl
    exact hn (Finset.mem_image.mpr ⟨i, label.mpr hu, rfl⟩)
  · rintro ⟨hu, hn⟩
    refine ⟨hu, ?_⟩
    intro hi
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
    exact hn i he.symm

private theorem transfer_eq : vertices (transfer A r x) = moved (vertices A) r x := by
  funext u
  apply propext
  change u ∈ retained A x ∪ leaves r (labels A x) ↔ _
  rw [Finset.mem_union, retained_iff, leaves, Finset.mem_image]
  unfold moved
  constructor
  · rintro (h|⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,label.mp hi,he.symm⟩
  · rintro (h|⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,label.mpr hi,he.symm⟩

private theorem original_union (A : Finset (List α)) (x : List α) :
    A = retained A x ∪ leaves x (labels A x) := by
  symm
  apply Finset.sdiff_union_of_subset
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  exact label.mp hi

private theorem moved_disjoint (T : Diametral (vertices A) r) (x : List α) :
    Disjoint (retained A x) (leaves r (labels A x)) := by
  apply Finset.disjoint_left.mpr
  intro u hu hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  have h := longest T (retained_iff.mp hu).1
  simp at h

omit [Fintype α] in
private theorem off_shorter (T : Diametral (vertices A) r)
    (B : LeafBranch (vertices A) r x) : x.length < r.length := by
  obtain ⟨i,hi⟩ := B.child
  have h := longest T hi
  simpa using h

private theorem core_ready (T : Diametral (vertices A) r)
    (hx : x ∈ A) (B : LeafBranch (vertices A) r x) :
    Core (retained A x) x r := by
  have ho := B.off
  have h := off_shorter T B
  have hx0 : x ≠ [] := by intro hh; simp [hh] at ho
  have hr0 : r ≠ [] := by intro hh; simp [hh] at h
  have hrx : r ≠ x := by intro hh; simp [hh] at h
  refine ⟨retained_iff.mpr ⟨by simpa using T.prefixes _ T.last 0, by simp⟩,
    retained_iff.mpr ⟨hx, ?_⟩, retained_iff.mpr ⟨T.last, ?_⟩, hx0, hr0, hrx⟩
  · intro i he
    have hh := congrArg List.length he
    simp at hh
  · intro i he
    have pref : ∀ w : List α, shared w (w ++ [i]) = w.length := by
      intro w
      induction w with
      | nil => simp [shared]
      | cons a l ih => simp [shared, ih]
    rw [he, pref] at ho
    exact lt_irrefl _ ho

private theorem child_is_leaf (B : LeafBranch (vertices A) r x)
    {i : α} (hi : i ∈ labels A x) : degree A (x ++ [i]) = 1 := by
  apply no_children (by simp)
  intro j hj
  have he := B.terminal i (label.mp hi) _ hj (x ++ [i]).length List.take_left
  have hl := congrArg List.length he
  simp at hl

private theorem moved_tree (T : Diametral (vertices A) r)
    (B : LeafBranch (vertices A) r x) {i : α} (hi : i ∈ labels A x) :
    Diametral (vertices (transfer A r x)) (r ++ [i]) := by
  rw [transfer_eq]
  exact moved_diameter T B (label.mp hi)

private theorem new_degree (T : Diametral (vertices A) r)
    (B : LeafBranch (vertices A) r x) (c : Core (retained A x) x r) :
    degree (transfer A r x) x = 1 ∧
    degree (transfer A r x) r = (labels A x).card + 1 ∧
    ∀ u, u ≠ x → u ≠ r → degree (transfer A r x) u = degree A u := by
  have hm : ∀ u, u ∈ transfer A r x ↔ moved (vertices A) r x u := by
    intro u
    change vertices _ u ↔ _
    rw [transfer_eq]
  refine ⟨no_children c.hx (fun i hi => (child_exchange T B i).2.1 ((hm _).mp hi)), ?_, ?_⟩
  · have he : labels (transfer A r x) r = labels A x := by
      ext i
      rw [label, label, hm]
      exact (child_exchange T B i).2.2.1
    simp [degree, he, c.hr]
  · intro u hux hur
    have he : labels (transfer A r x) u = labels A u := by
      ext i
      rw [label, label, hm]
      exact (child_exchange T B i).2.2.2 u hux hur
    rw [degree, degree, he]

/-- The transfer preserves the number of vertices. -/
theorem same_order (T : Diametral (vertices A) r) (x : List α) :
    (transfer A r x).card = A.card := by
  have h := congrArg Finset.card (original_union A x)
  rw [Finset.card_union_of_disjoint (show Disjoint (retained A x) _ from
    Finset.sdiff_disjoint), leaves_card] at h
  unfold transfer
  rw [Finset.card_union_of_disjoint (moved_disjoint T x), leaves_card]
  exact h.symm

omit [Fintype α] in
private theorem outside {u : List α} (hu : u ∈ others K x r) :
    u ∈ K ∧ u ≠ x ∧ u ≠ r := by
  simp only [others, Finset.mem_erase] at hu
  exact ⟨hu.2.2.2, hu.2.1, hu.1⟩

/-- Even the sum of any function of degree is preserved. -/
theorem same_degree_sums (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) (g : ℕ → ℝ) :
    (∑ v ∈ transfer A r x, g (degree (transfer A r x) v)) =
      ∑ v ∈ A, g (degree A v) := by
  have c := core_ready T hx B
  obtain ⟨hdx, hdr, hd⟩ := new_degree T B c
  have old := breakdown c (original_union A x) Finset.sdiff_disjoint
      (fun v => g (degree A v)) (g 1)
      (fun _ hi => congrArg g (child_is_leaf B hi))
  have new := breakdown c (show transfer A r x = _ from rfl) (moved_disjoint T x)
      (fun v => g (degree (transfer A r x) v)) (g 1)
      (fun _ hi => congrArg g (end_degree (moved_tree T B hi) (by simp)))
  have hd0 := hd [] (Ne.symm c.hx) (Ne.symm c.hr)
  have hd1 : degree A x = (labels A x).card + 1 := by simp [degree, c.hx]
  have hr := end_degree T c.hr
  have other :
      (∑ u ∈ others (retained A x) x r, g (degree (transfer A r x) u)) =
        ∑ u ∈ others (retained A x) x r, g (degree A u) := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    obtain ⟨_, h₁,h₂⟩ := outside hu
    exact congrArg g (hd u h₁ h₂)
  rw [new, old, other]
  simp only [hdx, hdr, hd0, hd1, hr, add_comm (g 1)]

/-- Equality of every multiplicity, including the largest degree. -/
theorem same_degree_counts (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) (m : ℕ) :
    ((transfer A r x).filter (fun u => degree (transfer A r x) u = m)).card =
      (A.filter (fun u => degree A u = m)).card := by
  have h := same_degree_sums T hx B (fun k => if k = m then 1 else 0)
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private theorem rest_eq (a b : ℝ) (A R : Finset (List α)) (r : List α) :
    ∑ u ∈ R, term a b A r u =
      rest a b (degree A) (ecc r) R.toList := by
  unfold rest term
  rw [← List.sum_toFinset _ (Finset.nodup_toList R), Finset.toList_toFinset]

private theorem old_eval (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) (a b : ℝ) :
    index a b A r =
      oldBlock a b r.length (ecc r x) (labels A x).card +
        rest a b (degree A) (ecc r) (others (retained A x) x r).toList := by
  have c := core_ready T hx B
  have he : IsEccentricity (vertices A) x (ecc r x) := eccentricity_eq T hx
  have hs := breakdown c (original_union A x) Finset.sdiff_disjoint
      (term a b A r) (((ecc r x : ℝ) + 1) ^ b) (by
        intro i hi
        have h := (branch_eccentricity T B (label.mp hi) he).1
        simp only [term, child_is_leaf B hi, same_ecc T h, Nat.cast_one, Nat.cast_add,
          Real.one_rpow, one_mul])
  have hd : degree A x = (labels A x).card + 1 := by simp [degree, c.hx]
  obtain ⟨hr,hz⟩ := old_ends T
  rw [index, hs, rest_eq]
  simp only [term, oldBlock, hd, end_degree T c.hr, zero_degree T c.hr, hz, hr,
    Nat.cast_one, Nat.cast_add, Real.one_rpow, one_mul]
  ring

private theorem new_eval (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) {i : α} (hi : i ∈ labels A x) (a b : ℝ) :
    index a b (transfer A r x) (r ++ [i]) =
      newBlock a b r.length (ecc (r ++ [i]) x) (labels A x).card +
        rest a b (degree A) (ecc (r ++ [i])) (others (retained A x) x r).toList := by
  have c := core_ready T hx B
  have ht := moved_tree T B hi
  have ht' := moved_diameter T B (label.mp hi)
  obtain ⟨hdx, hdr, hd⟩ := new_degree T B c
  obtain ⟨hr', hz', _⟩ := endpoint_eccentricities T B (label.mp hi)
  have hr := same_ecc ht' hr'
  have hz := same_ecc ht' hz'
  have hs := breakdown c (show transfer A r x = _ from rfl) (moved_disjoint T x)
      (term a b (transfer A r x) (r ++ [i])) (((r.length : ℝ) + 1) ^ b) (by
        intro j hj
        have h := (endpoint_eccentricities T B (label.mp hj)).2.2
        have hleaf := end_degree (moved_tree T B hj) (by simp)
        simp only [term, hleaf, same_ecc ht' h, Nat.cast_one, Nat.cast_add,
          Real.one_rpow, one_mul])
  have other :
      (∑ u ∈ others (retained A x) x r, term a b (transfer A r x) (r ++ [i]) u) =
        ∑ u ∈ others (retained A x) x r, term a b A (r ++ [i]) u := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    obtain ⟨_, h₁,h₂⟩ := outside hu
    simp only [term, hd u h₁ h₂]
  have hd0 := zero_degree ht (by simp)
  rw [index, hs, other, rest_eq]
  simp only [term, newBlock, hdx, hdr, hd0, hz, hr, Nat.cast_one, Nat.cast_add,
    Real.one_rpow, one_mul]
  ring

/-- A strict comparison of the two full vertex sums. No promise about
which terms occur in a block of the sum is required. -/
theorem transfer_strict (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) {i : α} (hi : i ∈ labels A x)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    index a b A r < index a b (transfer A r x) (r ++ [i]) := by
  have ht := moved_diameter T B (label.mp hi)
  have hx' : moved (vertices A) r x x :=
    Or.inl (retained_iff.mp (core_ready T hx B).donor)
  have hs := Finset.card_pos.mpr (show (labels A x).Nonempty from ⟨i,hi⟩)
  rw [old_eval T hx B, new_eval T hx B hi]
  refine leaf_move_strict T B a hb hs (eccentricity_eq T hx) (eccentricity_eq ht hx')
    _ _ _ _ ?_
  intro u hu
  have hk := retained_iff.mp (outside (Finset.mem_toList.mp hu)).1
  exact ⟨eccentricity_eq T hk.1, eccentricity_eq ht (Or.inl hk)⟩

/-- Maximum degree is exactly Δ, so merely staying below the cap is insufficient. -/
def ExactDegree (A : Finset (List α)) (Δ : ℕ) : Prop :=
  (∀ u ∈ A, degree A u ≤ Δ) ∧ ∃ u ∈ A, degree A u = Δ

def Caterpillar (A : Finset (List α)) (r : List α) : Prop :=
  ∀ u ∈ A, shared u r < u.length → degree A u = 1

theorem same_maximum (T : Diametral (vertices A) r) (hx : x ∈ A)
    (B : LeafBranch (vertices A) r x) {Δ : ℕ} (hΔ : ExactDegree A Δ) :
    ExactDegree (transfer A r x) Δ := by
  have eq : ∀ d, (∃ u ∈ transfer A r x, degree (transfer A r x) u = d) ↔
      ∃ u ∈ A, degree A u = d := by
    intro d
    have h := same_degree_counts T hx B d
    have h' := congrArg (fun n => 0 < n) h
    simpa only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter] using
      Iff.of_eq h'
  refine ⟨?_, (eq Δ).mpr hΔ.2⟩
  intro u hu
  obtain ⟨w,hw,he⟩ := (eq _).mp ⟨u,hu,rfl⟩
  exact he ▸ hΔ.1 w hw

omit [Fintype α] in
theorem diameter_short (T : Diametral (vertices A) r) :
    r.length + 1 ≤ A.card := by
  have h : Finset.range (r.length + 1) ⊆ A.image List.length := by
    intro i hi
    have hl := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨r.take i, T.prefixes r T.last i, ?_⟩
    rw [List.length_take, min_eq_left (by omega)]
  have hh := le_trans (Finset.card_le_card h) Finset.card_image_le
  rwa [Finset.card_range] at hh

/-- Unless every nonleaf lies on the spine, the diameter increases by one
while the order and exact maximum degree stay fixed and the index increases. -/
theorem improve (T : Diametral (vertices A) r)
    {Δ : ℕ} (hΔ : ExactDegree A Δ) (bad : ¬ Caterpillar A r)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (A' : Finset (List α)) (r' : List α),
      Diametral (vertices A') r' ∧ A'.card = A.card ∧ ExactDegree A' Δ ∧
      r'.length = r.length + 1 ∧ index a b A r < index a b A' r' := by
  have exists_bad : ∃ u, vertices A u ∧ shared u r < u.length ∧
      ∃ i, vertices A (u ++ [i]) := by
    by_contra h
    apply bad
    intro u hu hoff
    have hne : u ≠ [] := by intro he; simp [he] at hoff
    exact no_children hne (fun i hi => h ⟨u,hu,hoff,i,hi⟩)
  obtain ⟨x,hx,B⟩ := leaf_branch_exists T exists_bad
  obtain ⟨i,hi⟩ := B.child
  have hmem := label.mpr (show x ++ [i] ∈ A from hi)
  exact ⟨_,_, moved_tree T B hmem, same_order T x, same_maximum T hx B hΔ,
    by simp, transfer_strict T hx B hmem a hb⟩

/-- The strict improvement rules out every non-caterpillar maximizer,
for all real degree exponents, even when 0 < b < 1. -/
theorem maximizer_caterpillar (T : Diametral (vertices A) r)
    {Δ : ℕ} (hΔ : ExactDegree A Δ) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (maximal : ∀ (F : Finset (List α)) (p : List α), Diametral (vertices F) p →
      F.card = A.card → ExactDegree F Δ → index a b F p ≤ index a b A r) :
    Caterpillar A r := by
  by_contra h
  obtain ⟨F,p,ht,hn,hf,_,hs⟩ := improve T hΔ h a hb
  exact (not_lt_of_ge (maximal _ _ ht hn hf)) hs

/-- Constructive reduction in at most n-1-D moves. This version works
even without first assuming a maximizer exists. -/
theorem reduce_to_spine {A : Finset (List α)} {r : List α}
    (T : Diametral (vertices A) r)
    {Δ : ℕ} (hΔ : ExactDegree A Δ) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (F : Finset (List α)) (p : List α),
      Diametral (vertices F) p ∧ F.card = A.card ∧ ExactDegree F Δ ∧
      Caterpillar F p ∧ index a b A r ≤ index a b F p := by
  by_cases h : Caterpillar A r
  · exact ⟨A,r,T,rfl,hΔ,h,le_rfl⟩
  obtain ⟨F,p,ht,hn,hf,hl,hs⟩ := improve T hΔ h a hb
  obtain ⟨G,q,hg,hm,hq,hc,he⟩ := reduce_to_spine ht hf a hb
  exact ⟨G,q,hg,hm.trans hn,hq,hc,hs.le.trans he⟩
termination_by A.card - r.length
decreasing_by
  have bound := diameter_short T
  omega

end
end TreeExtrema.Reduction

/-! ## 6. The exact sum on a caterpillar -/

/-!
Extract the position of every vertex along the diameter. A caterpillar's
fibres consist of one spine vertex and its extra leaves. Both order and
score can then be computed from the fibre sizes alone.
-/
namespace TreeExtrema.Spine
open Geometry Reduction Allocation
noncomputable section
variable {α : Type} [DecidableEq α]

def interior (D : ℕ) : Finset ℕ := Finset.Ico 1 D

def positionE (D j : ℕ) := max j (D-j)

def satellites (A : Finset (List α)) (r : List α) (j : ℕ) :=
  A.filter (fun u => shared u r = j ∧ j < u.length)

def load (A : Finset (List α)) (r : List α) (j : ℕ) :=
  (satellites A r j).card

def fibre (A : Finset (List α)) (r : List α) (j : ℕ) :=
  A.filter (fun u => shared u r = j)

variable {A : Finset (List α)} {u r w : List α} {i j : ℕ}

theorem bounds (u r : List α) : shared u r ≤ u.length ∧ shared u r ≤ r.length := by
  induction u generalizing r with
  | nil => simp [shared]
  | cons a us ih =>
    cases r with
    | nil => simp [shared]
    | cons b rs =>
      have h := ih rs
      simp only [shared, List.length_cons]
      split <;> omega

theorem overlap (u r : List α) (j : ℕ) :
    j ≤ shared u r ↔ j ≤ u.length ∧ j ≤ r.length ∧ u.take j = r.take j := by
  induction j generalizing u r with
  | zero => simp
  | succ j ih =>
    cases u with
    | nil => simp [shared]
    | cons a us =>
      cases r with
      | nil => simp [shared]
      | cons b rs =>
        by_cases he : a = b
        · subst b; simp [shared, ih]
        · simp [shared, he]

theorem prefix_shared (r : List α) (h : j ≤ r.length) :
    shared (r.take j) r = j := by
  have hl : (r.take j).length = j := by simp [List.length_take, h]
  apply le_antisymm ((bounds _ _).1.trans hl.le)
  exact (overlap _ _ _).mpr ⟨hl.ge, h, by simp⟩

theorem identify (h : shared u r = u.length) : u = r.take u.length := by
  simpa using ((overlap u r u.length).mp h.ge).2.2

theorem trunk (T : Diametral (vertices A) r) (j : ℕ) : r.take j ∈ A :=
  T.prefixes r T.last j

theorem depth_limits (T : Diametral (vertices A) r) (hu : u ∈ A) :
    u.length ≤ r.length ∧ u.length ≤ 2 * shared u r := by
  have hz : vertices A [] := by simpa using T.prefixes _ T.last 0
  have h1 := T.bound u hu [] hz
  have h2 := T.bound u hu r T.last
  have h3 : Geometry.dist u [] = u.length := by cases u <;> simp [Geometry.dist, shared]
  unfold Geometry.dist at h2
  omega

theorem off_position (T : Diametral (vertices A) r) (hu : u ∈ A)
    (ho : shared u r < u.length) : shared u r ∈ interior r.length := by
  have h := depth_limits T hu
  rw [interior, Finset.mem_Ico]
  omega

theorem project (T : Diametral (vertices A) r) (hj : j ≤ r.length) :
    fibre A r j = insert (r.take j) (satellites A r j) := by
  ext v
  simp only [fibre, satellites, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro ⟨hv,he⟩
    by_cases h : j < v.length
    · exact Or.inr ⟨hv,he,h⟩
    · have hl := (bounds v r).1
      have hh : j = v.length := by omega
      exact Or.inl (hh.symm ▸ identify (he.trans hh))
  · rintro (rfl|⟨hv,he,_⟩)
    · exact ⟨trunk T j,prefix_shared r hj⟩
    · exact ⟨hv,he⟩

theorem spine_not_satellite (A : Finset (List α)) (r : List α) (j : ℕ) :
    r.take j ∉ satellites A r j := by
  simp [satellites, List.length_take]

private theorem end_fibre (T : Diametral (vertices A) r)
    (hj : j ≤ r.length) (hn : j ∉ interior r.length) :
    fibre A r j = {r.take j} := by
  have hs : satellites A r j = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hv,he,h⟩ := Finset.mem_filter.mp hu
    exact hn (he ▸ off_position T hv (by omega))
  rw [project T hj,hs]
  rfl

theorem by_position {M : Type} [AddCommMonoid M]
    (T : Diametral (vertices A) r) (hr : 1 ≤ r.length) (f : List α → M) :
    ∑ u ∈ A, f u =
      f [] + f r + ∑ j ∈ interior r.length, ∑ u ∈ fibre A r j, f u := by
  have hm : ∀ u ∈ A, shared u r ∈ Finset.range (r.length+1) := by
    intro u _
    have h := bounds u r
    exact Finset.mem_range.mpr (by omega)
  have hI : Finset.range (r.length+1) = insert 0 (insert r.length (interior r.length)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, interior, Finset.mem_Ico]
    omega
  have h0 : (0 : ℕ) ∉ interior r.length := by simp [interior]
  have hD : r.length ∉ interior r.length := by simp [interior]
  have h0' : (0 : ℕ) ∉ insert r.length (interior r.length) := by simp [h0,show 0 ≠ r.length by omega]
  have hs := (Finset.sum_fiberwise_of_maps_to (g := fun u => shared u r) hm f).symm
  change ∑ u ∈ A, f u = ∑ j ∈ Finset.range (r.length+1), ∑ u ∈ fibre A r j, f u at hs
  rw [hs, hI, Finset.sum_insert h0', Finset.sum_insert hD, end_fibre T (by omega) h0,
    end_fibre T le_rfl hD, Finset.sum_singleton, Finset.sum_singleton, List.take_zero,
    List.take_length, add_assoc]

theorem count (T : Diametral (vertices A) r) (hr : 1 ≤ r.length) :
    A.card = r.length+1 + ∑ j ∈ interior r.length, load A r j := by
  have hs := by_position T hr (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
  have hh : (∑ j ∈ interior r.length, (fibre A r j).card) =
      ∑ j ∈ interior r.length, (load A r j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_Ico.mp hj).2
    rw [project T h.le, Finset.card_insert_of_notMem (spine_not_satellite _ _ _)]
    rfl
  rw [hh, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      show (interior r.length).card = r.length - 1 from Nat.card_Ico _ _] at hs
  omega

theorem same_place (hu : shared u r = j) (hw : i ≤ u.length) (hj : j ≤ i) :
    shared (u.take i) r = j := by
  have h := (overlap u r j).mp hu.ge
  apply le_antisymm
  · let k := shared (u.take i) r
    have hh := (overlap (u.take i) r k).mp le_rfl
    have hi : k ≤ i := hh.1.trans (by simp)
    have hk : k ≤ shared u r :=
      (overlap u r k).mpr ⟨hi.trans hw, hh.2.1, by
        have he := hh.2.2
        rw [List.take_take, min_eq_left hi] at he
        exact he⟩
    exact hk.trans hu.le
  · exact (overlap _ _ _).mpr ⟨by simp [hj,h.1], h.2.1, by
      rw [List.take_take, min_eq_left hj, h.2.2]⟩

theorem spine_ecc (r : List α) (hj : j ≤ r.length) :
    ecc r (r.take j) = positionE r.length j := by
  have hzero : Geometry.dist (r.take j) [] = j := by
    have h : ∀ v : List α, Geometry.dist v [] = v.length := by
      intro v
      cases v <;> simp [Geometry.dist, shared]
    simp [h, hj]
  rw [ecc, hzero, Geometry.dist, prefix_shared r hj, List.length_take, positionE]
  omega

omit [DecidableEq α] in
theorem edge_test {x y : List α} :
    (∃ i, y = x ++ [i]) ↔ y.length = x.length + 1 ∧ y.take x.length = x := by
  constructor
  · rintro ⟨i,rfl⟩
    simp
  · rintro ⟨h,he⟩
    have hl : x.length < y.length := by omega
    refine ⟨y[x.length],?_⟩
    have hq := List.take_succ_eq_append_getElem hl
    rw [List.take_of_length_le h.le, he] at hq
    exact hq

variable [Fintype α]

theorem caterpillar_depth (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hu : u ∈ A) : u.length ≤ shared u r + 1 := by
  by_contra h
  let j := shared u r
  have hj : j + 1 < u.length := by unfold j; omega
  have hs := same_place (r := r) (u := u) (j := j) rfl hj.le (by omega)
  have hv : u.take (j+1) ∈ A := T.prefixes _ hu _
  have hl : (u.take (j+1)).length = j+1 := by simp [hj.le]
  have he := C _ hv (by omega)
  have hn : u.take (j+1) ≠ [] := by intro he'; rw [he'] at hl; simp at hl
  have hw : u.take (j+1) ++ [u[j+1]] ∈ A := by
    rw [← List.take_succ_eq_append_getElem hj]
    exact T.prefixes _ hu _
  have hp := Finset.card_pos.mpr (show (labels A (u.take (j+1))).Nonempty from
    ⟨_,label.mpr hw⟩)
  rw [degree, if_neg hn] at he
  omega

theorem spine_children (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hj : j < r.length) :
    leaves (r.take j) (labels A (r.take j)) =
      insert (r.take (j+1)) (satellites A r j) := by
  have hl : (r.take j).length = j := by simp [hj.le]
  ext v
  have hiff : v ∈ leaves (r.take j) (labels A (r.take j)) ↔
      v ∈ A ∧ v.length = j+1 ∧ v.take j = r.take j := by
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨label.mp hi, by simp [hl], by simpa only [hl] using
        (List.take_left (l₁ := r.take j) (l₂ := [i]))⟩
    · rintro ⟨hv,hh,he⟩
      obtain ⟨i,rfl⟩ := (edge_test (x := r.take j) (y := v)).mpr (by rw [hl]; exact ⟨hh,he⟩)
      exact Finset.mem_image.mpr ⟨i,label.mpr hv,rfl⟩
  rw [hiff, Finset.mem_insert, satellites, Finset.mem_filter]
  constructor
  · rintro ⟨hv,hh,he⟩
    have hk := (overlap v r j).mpr ⟨by omega,hj.le,he⟩
    have hb := bounds v r
    by_cases h : shared v r = v.length
    · exact Or.inl <| (identify h).trans (by rw [hh])
    · exact Or.inr ⟨hv,by omega, by omega⟩
  · rintro (rfl|⟨hv,he,ho⟩)
    · exact ⟨trunk T _,by simp [show j+1 ≤ r.length by omega],by rw [List.take_take,min_eq_left (by omega)]⟩
    · have h := caterpillar_depth T C hv
      exact ⟨hv,by omega, ((overlap _ _ _).mp he.ge).2.2⟩

theorem trunk_degree (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hj : j ∈ interior r.length) : degree A (r.take j) = load A r j + 2 := by
  obtain ⟨hj0,hjD⟩ := Finset.mem_Ico.mp hj
  have hn : r.take j ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp [hjD.le] at hl
    omega
  have he := congrArg Finset.card (spine_children T C hjD)
  have hnot : r.take (j+1) ∉ satellites A r j := by
    simp [satellites,prefix_shared r (show j+1 ≤ r.length by omega)]
  unfold leaves at he
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.append_singleton_inj.mp h).2),
      Finset.card_insert_of_notMem hnot] at he
  rw [degree, if_neg hn, he]
  rfl

theorem two_ends (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hr : 1 ≤ r.length) : degree A [] = 1 ∧ degree A r = 1 := by
  have h0 := spine_children T C (j := 0) hr
  have hs : satellites A r 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hv
    have h := depth_limits T hm
    omega
  have hc := congrArg Finset.card h0
  unfold leaves at hc
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.append_singleton_inj.mp h).2),
      hs,List.take_zero] at hc
  have hnil : labels A r = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have h := (depth_limits T (label.mp hi)).1
    simp at h
  have hn : r ≠ [] := by intro h; simp [h] at hr
  constructor
  · simpa [degree] using hc
  · simp [degree,hnil,hn]

theorem satellite_ecc (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hu : u ∈ satellites A r j) :
    ecc r u = positionE r.length j + 1 ∧ degree A u = 1 := by
  obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hu
  have h := caterpillar_depth T C hm
  have hb := bounds u r
  have hzero : Geometry.dist u [] = u.length := by cases u <;> simp [Geometry.dist, shared]
  refine ⟨?_, C u hm (by omega)⟩
  rw [ecc, hzero, Geometry.dist, positionE]
  omega

theorem evaluate_fibre (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hj : j ∈ interior r.length) (a b : ℝ) :
    (∑ u ∈ fibre A r j, term a b A r u) =
      site a b (positionE r.length j) (load A r j) := by
  have hjD := (Finset.mem_Ico.mp hj).2.le
  have hs : (∑ u ∈ satellites A r j, term a b A r u) =
      (load A r j : ℝ) * ((positionE r.length j : ℝ) + 1)^b := by
    calc
      _ = ∑ _u ∈ satellites A r j, ((positionE r.length j : ℝ) + 1)^b := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        obtain ⟨he,hd⟩ := satellite_ecc T C hu
        simp only [term,he,hd,Nat.cast_add,Nat.cast_one,Real.one_rpow,one_mul]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,load]
  rw [project T hjD, Finset.sum_insert (spine_not_satellite _ _ _), hs]
  simp only [term, trunk_degree T C hj, spine_ecc r hjD, site, Nat.cast_add, Nat.cast_ofNat]

/-- The full index, with the two endpoints counted separately and
one term for each internal position and its attached leaves. -/
theorem evaluate (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hr : 1 ≤ r.length) (a b : ℝ) :
    index a b A r = 2 * (r.length : ℝ)^b +
      ∑ j ∈ interior r.length, site a b (positionE r.length j) (load A r j) := by
  obtain ⟨hd0,hdr⟩ := two_ends T C hr
  have he0 : ecc r [] = r.length := by simp [ecc,Geometry.dist,shared]
  have her := spine_ecc r (j := r.length) le_rfl
  simp [positionE] at her
  rw [index, by_position T hr]
  congr 1
  · simp only [term, hd0, hdr, he0, her, Nat.cast_one, Real.one_rpow, one_mul, two_mul]
  · exact Finset.sum_congr rfl (fun _ hj => evaluate_fibre T C hj a b)

/-- Loads are capped at Δ−2 and some load reaches the cap. -/
theorem exact_iff (T : Diametral (vertices A) r) (C : Caterpillar A r)
    (hr : 1 ≤ r.length) (c : ℕ) :
    ExactDegree A (c+2) ↔
    (∀ j ∈ interior r.length, load A r j ≤ c) ∧
    ∃ j ∈ interior r.length, load A r j = c := by
  have hm : ∀ v ∈ A, degree A v = 1 ∨
      ∃ j ∈ interior r.length, degree A v = load A r j + 2 := by
    intro v hv
    by_cases hoff : shared v r < v.length
    · exact Or.inl (C _ hv hoff)
    have he : shared v r = v.length := by have h := bounds v r; omega
    have hp := identify he
    have hs := depth_limits T hv
    obtain ⟨hd0,hdr⟩ := two_ends T C hr
    by_cases hz : v.length = 0
    · rw [hz,List.take_zero] at hp
      exact Or.inl (hp.symm ▸ hd0)
    by_cases hd : v.length = r.length
    · rw [hd,List.take_length] at hp
      exact Or.inl (hp.symm ▸ hdr)
    have hj : v.length ∈ interior r.length := Finset.mem_Ico.mpr (by omega)
    exact Or.inr ⟨v.length,hj,(congrArg (degree A) hp).trans (trunk_degree T C hj)⟩
  constructor
  · rintro ⟨hcap,v,hv,hmax⟩
    constructor
    · intro j hj
      have h := hcap _ (trunk T j)
      rw [trunk_degree T C hj] at h
      omega
    · rcases hm v hv with h|⟨j,hj,h⟩
      · omega
      · exact ⟨j,hj,by omega⟩
  · rintro ⟨hcap,j,hj,hmax⟩
    refine ⟨?_, r.take j, trunk T _, by rw [trunk_degree T C hj, hmax]⟩
    intro v hv
    rcases hm v hv with h|⟨i,hi,h⟩
    · omega
    · have hc := hcap _ hi
      omega

theorem positive_diameter (T : Diametral (vertices A) r) {Δ : ℕ}
    (hΔ : ExactDegree A Δ) (hd : 0 < Δ) : 1 ≤ r.length := by
  by_contra hh
  obtain ⟨u,hu,hm⟩ := hΔ.2
  have hl := depth_limits T hu
  have he : u = [] := List.length_eq_zero_iff.mp (by omega)
  have he' : labels A u = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have h := (depth_limits T (label.mp hi)).1
    rw [List.length_append,List.length_singleton] at h
    omega
  rw [degree, he', if_pos he, Finset.card_empty] at hm
  omega

end
end TreeExtrema.Spine

/-! ## 7. Realizing a prescribed caterpillar -/

/-!
Explicit word trees witnessing the proposed upper bound. A spine edge
uses none. The t extra leaves at a site use the first t labels some i.
-/
namespace TreeExtrema.Shape
open Geometry Reduction Spine
noncomputable section
variable {α : Type} [DecidableEq α] {A : Finset (List α)} {r : List α}

theorem common (x y z : List α) :
    min (shared x z) (shared y z) ≤ shared x y := by
  let k := min (shared x z) (shared y z)
  have hx := (overlap x z k).mp (min_le_left _ _)
  have hy := (overlap y z k).mp (min_le_right _ _)
  exact (overlap x y k).mpr ⟨hx.1,hy.1,hx.2.2.trans hy.2.2.symm⟩

theorem from_depths (last : r ∈ A)
    (closed : ∀ u ∈ A, ∀ i, u.take i ∈ A)
    (depths : ∀ u ∈ A, u.length ≤ r.length ∧ u.length ≤ 2 * shared u r) :
    Diametral (vertices A) r := by
  refine ⟨last, closed, ?_⟩
  intro u hu v hv
  have h1 := depths u hu
  have h2 := depths v hv
  have h3 := common u v r
  unfold Geometry.dist
  omega

theorem side_child (v r : List α) (i : α) (h : shared v r < v.length) :
    shared (v ++ [i]) r = shared v r := by
  have hl : v.length ≤ (v ++ [i]).length := by simp
  have hb := bounds v r
  have he : shared (v ++ [i]) r ≤ v.length := by
    by_contra hc
    have ht := (overlap (v ++ [i]) r v.length).mp (by omega)
    rw [List.take_left] at ht
    have hm := (overlap v r v.length).mpr ⟨le_rfl,ht.2.1,by rw [List.take_length]; exact ht.2.2⟩
    omega
  have hq := same_place (r := r) (u := v ++ [i]) rfl hl he
  rw [List.take_left] at hq
  exact hq.symm

theorem shallow [Fintype α] (h : ∀ u ∈ A, u.length ≤ shared u r + 1) :
    Caterpillar A r := by
  intro v hv ho
  have hz : v ≠ [] := by intro e; simp [e] at ho
  have he : labels A v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hh := h _ (label.mp hi)
    rw [side_child v r i ho, List.length_append, List.length_singleton] at hh
    omega
  simp [degree, hz, he]

abbrev Letter (c : ℕ) := Option (Fin c)

def rod (c j : ℕ) : List (Letter c) := List.replicate j none

def twig (c j : ℕ) (k : Fin c) : List (Letter c) := rod c j ++ [some k]

def spray (c j t : ℕ) : Finset (List (Letter c)) :=
  (Finset.univ.filter (fun i : Fin c => i.val < t)).image (twig c j)

def build (c D : ℕ) (t : ℕ → ℕ) : Finset (List (Letter c)) :=
  (Finset.range (D+1)).image (rod c) ∪ (interior D).biUnion (fun j => spray c j (t j))

variable {c D j : ℕ} {t : ℕ → ℕ}

@[simp] theorem rod_length (c j : ℕ) : (rod c j).length = j := by simp [rod]
@[simp] theorem twig_length (c j : ℕ) (k : Fin c) : (twig c j k).length = j+1 := by
  simp [twig]

theorem prefix_rod (c D j : ℕ) : (rod c D).take j = rod c (min j D) := by
  simp [rod,List.take_replicate]

theorem rod_position (c : ℕ) (h : j ≤ D) : shared (rod c j) (rod c D) = j := by
  have hh := prefix_shared (rod c D) (j := j) (by simp [h])
  rwa [prefix_rod, min_eq_left h] at hh

theorem twig_position (c : ℕ) (k : Fin c) (h : j < D) :
    shared (twig c j k) (rod c D) = j := by
  induction j generalizing D with
  | zero =>
    cases D with
    | zero => omega
    | succ D => simp [twig, rod, List.replicate_succ, shared]
  | succ j ih =>
    cases D with
    | zero => omega
    | succ D =>
      have he := ih (D := D) (by omega)
      unfold twig rod at he ⊢
      simp only [List.replicate_succ, List.cons_append, shared, if_true, he]

theorem mem_build {v : List (Letter c)} :
    v ∈ build c D t ↔ (∃ j ≤ D, rod c j = v) ∨
      ∃ j ∈ interior D, ∃ k : Fin c, k.val < t j ∧ twig c j k = v := by
  simp [build,spray,Finset.mem_biUnion]

theorem rod_mem (t : ℕ → ℕ) (c : ℕ) (h : j ≤ D) : rod c j ∈ build c D t :=
  mem_build.mpr (Or.inl ⟨j,h,rfl⟩)

theorem built_diameter (c D : ℕ) (t : ℕ → ℕ) :
    Diametral (vertices (build c D t)) (rod c D) := by
  apply from_depths (rod_mem _ _ le_rfl)
  · intro u hu i
    rcases mem_build.mp hu with ⟨j,hj,rfl⟩|⟨j,hj,k,_,rfl⟩
    · rw [prefix_rod]
      exact rod_mem _ _ (by omega)
    · by_cases hi : i ≤ j
      · have hjD := (Finset.mem_Ico.mp hj).2
        unfold twig
        rw [List.take_append_of_le_length (by simp [hi]),prefix_rod]
        exact rod_mem _ _ (by omega)
      · rwa [List.take_of_length_le (by rw [twig_length]; omega)]
  · intro u hu
    rcases mem_build.mp hu with ⟨j,hj,rfl⟩|⟨j,hj,k,_,rfl⟩
    · rw [rod_position c hj, rod_length, rod_length]
      omega
    · obtain ⟨h0,hD⟩ := Finset.mem_Ico.mp hj
      rw [twig_position c k hD, twig_length, rod_length]
      omega

theorem built_caterpillar (c D : ℕ) (t : ℕ → ℕ) :
    Caterpillar (build c D t) (rod c D) := by
  apply shallow
  intro u hu
  rcases mem_build.mp hu with ⟨j,hj,rfl⟩|⟨j,hj,k,_,rfl⟩
  · rw [rod_position c hj,rod_length]
    omega
  · rw [twig_position c k (Finset.mem_Ico.mp hj).2,twig_length]

theorem built_load (hj : j ∈ interior D) (hc : t j ≤ c) :
    load (build c D t) (rod c D) j = t j := by
  have he : satellites (build c D t) (rod c D) j = spray c j (t j) := by
    ext u
    rw [satellites, Finset.mem_filter, spray, Finset.mem_image]
    constructor
    · rintro ⟨hu,hs,hl⟩
      rcases mem_build.mp hu with ⟨i,hi,rfl⟩|⟨i,hi,k,hk,rfl⟩
      · rw [rod_position c hi] at hs
        rw [rod_length] at hl
        omega
      · rw [twig_position c k (Finset.mem_Ico.mp hi).2] at hs
        subst i
        exact ⟨k, by simp [hk],rfl⟩
    · rintro ⟨k,hk,rfl⟩
      have hm := (mem_build (t := t)).mpr (Or.inr ⟨j,hj,k,(Finset.mem_filter.mp hk).2,rfl⟩)
      exact ⟨hm, twig_position c k (Finset.mem_Ico.mp hj).2, by simp⟩
  have hi : Function.Injective (twig c j) := by
    intro i k h
    exact Option.some.inj (List.append_singleton_inj.mp h).2
  rw [load, he, spray, Finset.card_image_of_injective _ hi, Fin.card_filter_val_lt,
    min_eq_right hc]

theorem realize (hD : 1 ≤ D) (hcap : ∀ j ∈ interior D, t j ≤ c)
    (hfull : ∃ j ∈ interior D, t j = c) (a b : ℝ) :
    (build c D t).card = D + 1 + ∑ j ∈ interior D, t j ∧
    ExactDegree (build c D t) (c+2) ∧
    index a b (build c D t) (rod c D) =
      2 * (D : ℝ)^b + ∑ j ∈ interior D, Allocation.site a b (positionE D j) (t j) := by
  have ht := built_diameter c D t
  have hC := built_caterpillar c D t
  have hr : 1 ≤ (rod c D).length := by simpa using hD
  have hn := count ht hr
  have hm := exact_iff ht hC hr c
  have he := evaluate ht hC hr a b
  simp only [rod_length] at hn hm he
  refine ⟨?_,hm.mpr ⟨?_,?_⟩,?_⟩
  · rw [hn]
    exact congrArg (fun x => D+1+x) (Finset.sum_congr rfl (fun j hj => built_load hj (hcap j hj)))
  · intro j hj
    rw [built_load hj (hcap j hj)]
    exact hcap _ hj
  · obtain ⟨j,hj,h⟩ := hfull
    exact ⟨j,hj,(built_load hj (hcap j hj)).trans h⟩
  · rw [he]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [built_load hj (hcap j hj)]

end
end TreeExtrema.Shape

/-! ## 8. The sharp maximum and its attainment -/

/-!
The sharp upper bound for arbitrary finite word trees rooted at a
diameter endpoint. The parameter c is Δ−2. The formula compares just
one number per feasible diameter. Both directions are proved here.
-/
namespace TreeExtrema.Upper
open Geometry Reduction Spine Shape Allocation
noncomputable section

def ahead (D i j : ℕ) := decide (positionE D j ≤ positionE D i)

def positions (D : ℕ) := (interior D).toList.mergeSort (ahead D)

def radii (D : ℕ) := (positions D).map (positionE D)

def sites (D : ℕ) (t : ℕ → ℕ) :=
  (positions D).map (fun j => (positionE D j, t j))

def feasible (n c D : ℕ) : Prop :=
  2 ≤ D ∧ D + 1 + c ≤ n ∧ n ≤ D + 1 + (D - 1) * c

def value (a b : ℝ) (n c D : ℕ) : ℝ :=
  2 * (D : ℝ)^b + packed a b c (radii D) (n - (D+1))

variable {n c D j : ℕ}

theorem pos_mem : j ∈ positions D ↔ j ∈ interior D := by
  simp [positions]

theorem pos_distinct (D : ℕ) : (positions D).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem positions_set (D : ℕ) : (positions D).toFinset = interior D := by
  ext i
  simp [pos_mem]

theorem radii_len (D : ℕ) : (radii D).length = D - 1 := by
  rw [radii, List.length_map, ← List.toFinset_card_of_nodup (pos_distinct D), positions_set,
    Spine.interior, Nat.card_Ico]

theorem descending (D : ℕ) : ordered (radii D) := by
  have ht : ∀ i j k, ahead D i j = true → ahead D j k = true → ahead D i k = true := by
    simp only [ahead, decide_eq_true_eq]
    intro i j k h1 h2
    exact h2.trans h1
  have hu : ∀ i j, (ahead D i j || ahead D j i) = true := by
    intro i j
    simp only [ahead, Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hs := List.pairwise_mergeSort ht hu (interior D).toList
  have aux : ∀ l : List ℕ, (∀ j ∈ l, j ∈ interior D) →
      l.Pairwise (fun i j => ahead D i j = true) → ordered (l.map (positionE D)) := by
    intro l
    induction l with
    | nil => simp [ordered]
    | cons i is ih =>
      intro hm hp
      obtain ⟨hf,htail⟩ := List.pairwise_cons.mp hp
      rw [List.map_cons,ordered]
      have hi := (Finset.mem_Ico.mp (hm i (by simp))).1
      refine ⟨hi.trans (le_max_left _ _), ?_, ih (fun _ h => hm _ (List.mem_cons_of_mem _ h)) htail⟩
      intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact of_decide_eq_true (hf j hj)
  exact aux (positions D) (fun _ h => pos_mem.mp h) hs

private theorem sum_positions {M : Type} [AddCommMonoid M] (D : ℕ) (f : ℕ → M) :
    ((positions D).map f).sum = ∑ j ∈ interior D, f j := by
  rw [← List.sum_toFinset _ (pos_distinct D), positions_set]

private theorem site_radii (D : ℕ) (t : ℕ → ℕ) :
    (sites D t).map Prod.fst = radii D := by simp [sites, radii, Function.comp_def]

private theorem site_leaves (D : ℕ) (t : ℕ → ℕ) :
    ((sites D t).map Prod.snd).sum = ∑ j ∈ interior D, t j := by
  simp [sites, Function.comp_def, sum_positions]

private theorem site_value (a b : ℝ) (D : ℕ) (t : ℕ → ℕ) :
    ((sites D t).map (fun x => site a b x.1 x.2)).sum =
      ∑ j ∈ interior D, site a b (positionE D j) (t j) := by
  simp [sites, Function.comp_def, sum_positions]

private theorem to_load (p : List ℕ) (hn : p.Nodup)
    (xs : List (ℕ × ℕ)) (h : xs.map Prod.fst = p.map (positionE D)) :
    ∃ t : ℕ → ℕ, p.map (fun j => (positionE D j, t j)) = xs := by
  induction p generalizing xs with
  | nil =>
    have he : xs = [] := by simpa using h
    exact ⟨fun _ => 0, by simp [he]⟩
  | cons j js ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨hj,hjs⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨t,ht⟩ := ih hjs xs h.2
      refine ⟨fun i => if i = j then x.2 else t i, ?_⟩
      simp only [List.map_cons, if_true, ← h.1, Prod.mk.eta, ← ht, List.cons.injEq, true_and]
      refine List.map_congr_left ?_
      intro i hi
      have hne : i ≠ j := by intro hh; exact hj (hh ▸ hi)
      simp [hne]

theorem packed_assignment (a b : ℝ) (hf : feasible n c D) :
    ∃ t : ℕ → ℕ, (∀ j ∈ interior D, t j ≤ c) ∧
      (∃ j ∈ interior D, t j = c) ∧ D + 1 + (∑ j ∈ interior D, t j) = n ∧
      2 * (D : ℝ)^b + (∑ j ∈ interior D, site a b (positionE D j) (t j)) = value a b n c D := by
  obtain ⟨hD,hmin,hmax⟩ := hf
  have hk : n-(D+1) ≤ (radii D).length*c := by rw [radii_len]; omega
  obtain ⟨xs,he,hs,hc,hfull,hv⟩ := packed_attained a b c _ _ hk
  obtain ⟨t,ht⟩ := to_load (positions D) (pos_distinct D) xs he
  change sites D t = xs at ht
  have hne : radii D ≠ [] := by
    intro hh
    have hl := radii_len D
    rw [hh,List.length_nil] at hl
    omega
  obtain ⟨e,hmem⟩ := hfull (by omega) hne
  rw [← ht, site_leaves] at hs
  rw [← ht, site_value] at hv
  rw [← ht, sites] at hmem
  refine ⟨t, ?_, ?_, by omega, by rw [value,hv]⟩
  · intro j hj
    have hm : (positionE D j,t j) ∈ xs := by
      rw [← ht]
      exact List.mem_map.mpr ⟨j,pos_mem.mpr hj,rfl⟩
    exact hc _ hm
  · obtain ⟨j,hj,heq⟩ := List.mem_map.mp hmem
    exact ⟨j,pos_mem.mp hj,(Prod.mk.inj heq).2⟩

/-- Every candidate value is realized by an actual vertex set of n
words with maximum degree exactly c+2. -/
theorem attained (a b : ℝ) (hf : feasible n c D) :
    ∃ (A : Finset (List (Letter c))) (r : List (Letter c)),
      Diametral (vertices A) r ∧ A.card = n ∧ ExactDegree A (c+2) ∧
      r.length = D ∧ Caterpillar A r ∧ index a b A r = value a b n c D := by
  obtain ⟨t,hcap,hfull,hn,he⟩ := packed_assignment a b hf
  obtain ⟨hsize,hdeg,hval⟩ := realize (le_trans (by decide) hf.1) hcap hfull a b
  exact ⟨_,_,built_diameter c D t,hsize.trans hn,hdeg,rod_length _ _,
    built_caterpillar _ _ _,hval.trans he⟩

theorem candidate {α : Type} [DecidableEq α] [Fintype α]
    {A : Finset (List α)} {r : List α}
    (T : Diametral (vertices A) r) (C : Caterpillar A r) (hΔ : ExactDegree A (c+2))
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    feasible A.card c r.length ∧ index a b A r ≤ value a b A.card c r.length := by
  have hr := positive_diameter T hΔ (by omega)
  obtain ⟨hcap,j,hj,hfull⟩ := (exact_iff T C hr c).mp hΔ
  have hn := count T hr
  have hmin := Finset.single_le_sum (f := load A r) (fun _ _ => Nat.zero_le _) hj
  have hmax := Finset.sum_le_card_nsmul _ _ _ hcap
  rw [Spine.interior, Nat.card_Ico,smul_eq_mul] at hmax
  change (∑ i ∈ interior r.length, load A r i) ≤ (r.length - 1)*c at hmax
  obtain ⟨hj0,hjD⟩ := Finset.mem_Ico.mp hj
  have hk : A.card - (r.length+1) = ∑ i ∈ interior r.length, load A r i := by omega
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  have hs := packed_upper ha hb c (sites r.length (load A r)) (by rw [site_radii]; exact descending _)
    (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact hcap i (pos_mem.mp hi))
  rw [site_value,site_radii,site_leaves] at hs
  rw [evaluate T C hr,value,hk]
  exact add_le_add le_rfl hs

theorem dominates {α : Type} [DecidableEq α] [Fintype α]
    {A : Finset (List α)} {r : List α}
    (T : Diametral (vertices A) r) (hΔ : ExactDegree A (c+2))
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ D, feasible A.card c D ∧ index a b A r ≤ value a b A.card c D := by
  obtain ⟨F,p,ht,hn,hf,hc,hle⟩ := reduce_to_spine T hΔ a hb
  obtain ⟨hfeas,hval⟩ := candidate ht hc hf ha hb
  rw [hn] at hfeas hval
  exact ⟨p.length,hfeas,hle.trans hval⟩

theorem best_diameter (a b : ℝ) (hn : c+3 ≤ n) :
    ∃ D, feasible n c D ∧ ∀ d, feasible n c d → value a b n c d ≤ value a b n c D := by
  classical
  let ds := (Finset.range n).filter (feasible n c)
  have hh : ∀ d, d ∈ ds ↔ feasible n c d := by
    intro d
    unfold ds
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by have h1 := h.2.1; omega,h⟩⟩
  have hne : ds.Nonempty := by
    let d := n - (c+1)
    have hd : 2 ≤ d := by unfold d; omega
    have h := Nat.mul_le_mul_right c (show 1 ≤ d-1 by omega)
    rw [one_mul] at h
    have he : d+1+c = n := by unfold d; omega
    exact ⟨d,(hh d).mpr ⟨hd,he.le,by omega⟩⟩
  obtain ⟨D,hD,hm⟩ := Finset.exists_max_image ds (value a b n c) hne
  exact ⟨D,(hh D).mp hD,fun d h => hm d ((hh d).mpr h)⟩

/-- The sharp upper bound, including attainability. The maximizing
diameter is chosen independently of the alphabet and the input tree. -/
theorem sharp_upper (hn : c+3 ≤ n) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ D, feasible n c D ∧
      (∀ d, feasible n c d → value a b n c d ≤ value a b n c D) ∧
      (∀ (α : Type) [DecidableEq α] [Fintype α] (A : Finset (List α)) (r : List α),
        Diametral (vertices A) r → A.card = n → ExactDegree A (c+2) →
        index a b A r ≤ value a b n c D) ∧
      (∃ (F : Finset (List (Letter c))) (p : List (Letter c)),
        Diametral (vertices F) p ∧ F.card = n ∧ ExactDegree F (c+2) ∧
        p.length = D ∧ Caterpillar F p ∧ index a b F p = value a b n c D) := by
  obtain ⟨D,hD,hmax⟩ := best_diameter a b hn
  refine ⟨D,hD,hmax,?_,attained a b hD⟩
  intro α _ _ A r ht hsize hdeg
  obtain ⟨d,hf,he⟩ := dominates ht hdeg ha hb
  rw [hsize] at hf he
  exact he.trans (hmax _ hf)

end
end TreeExtrema.Upper

/-! ## 9. The optimal allocation at a single level -/

/-!
One level of a tree viewed from its center. P consists of the one or two
vertices on the diameter. Each of them has two neighbours along it. Every
other vertex has a parent. The function k counts children off the spine.
-/
namespace TreeExtrema.Rows
open Allocation
noncomputable section

def balance (a : ℝ) (m s : ℕ) :=
  ((m - s%m : ℕ) : ℝ) * weight a (s/m) + (s%m : ℕ) * weight a (s/m+1)

def cost (a : ℝ) (H m s : ℕ) (z : Bool) : ℝ :=
  if m = 1 then (s : ℝ)^a
  else if z then weight a H + balance a (m-1) (s-H)
  else balance a m s

def admissible (H m s : ℕ) (z : Bool) : Prop :=
  2 ≤ s ∧ if m = 1 then s ≤ H+1 ∧ (z = true → s = H+1)
  else s ≤ m*H ∧ (z = true → H+1 ≤ s)

variable {β : Type} [DecidableEq β]
variable {U P : Finset β} {s H : ℕ} {z : Bool} {a : ℝ}

structure Supports (U P : Finset β) : Prop where
  sub : P ⊆ U
  size : P.card = min U.card 2
  pos : 1 ≤ U.card

def parts (P : Finset β) (k : β → ℕ) (v : β) : ℕ :=
  k v + if v ∈ P then 1 else 0

structure Valid (U P : Finset β) (k : β → ℕ) (H s : ℕ) (z : Bool) : Prop where
  size : s = 2 + ∑ v ∈ U, k v
  cap : ∀ v ∈ U, parts P k v ≤ H
  mark : z = true → ∃ v ∈ U, parts P k v = H

def actual (a : ℝ) (U P : Finset β) (k : β → ℕ) :=
  ∑ v ∈ U, weight a (parts P k v)

theorem balance_le (ha : a < 0) (hpos : 0 < U.card) (f : β → ℕ)
    (hs : ∑ v ∈ U, f v = s) :
    balance a U.card s ≤ ∑ v ∈ U, weight a (f v) := by
  have hm := Nat.mod_lt s hpos
  have hsum : (U.toList.map f).sum = U.card * (s/U.card) + s%U.card := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList U), Finset.toList_toFinset, hs,
      Nat.div_add_mod]
  have h := balanced_lower ha (U.toList.map f) (s/U.card) (s%U.card)
    (by simpa using hsum) (by simpa using hm.le)
  simp only [List.length_map, Finset.length_toList, List.map_map, Function.comp_def] at h
  rw [← List.sum_toFinset _ (Finset.nodup_toList U), Finset.toList_toFinset] at h
  exact h

/-- Realize a balanced row with at least one child at each prescribed
arm vertex. The set P may be smaller after a maximum has been reserved. -/
theorem fill (a : ℝ) (hpos : 0 < U.card) (hp : P ⊆ U)
    (hneed : P.card ≤ s) (hroom : s ≤ U.card*H) :
    ∃ f : β → ℕ, (∑ v ∈ U, f v) = s ∧ (∀ v ∈ U, f v ≤ H) ∧
      (∀ v ∈ P, 1 ≤ f v) ∧ (∑ v ∈ U, weight a (f v)) = balance a U.card s := by
  let q := s/U.card
  let r := s%U.card
  have he : U.card*q+r = s := Nat.div_add_mod s U.card
  have hr : r < U.card := Nat.mod_lt _ hpos
  have select : ∃ W : Finset β, W ⊆ U ∧ W.card = r ∧ (q = 0 → P ⊆ W) := by
    by_cases hq : q = 0
    · rw [hq, Nat.mul_zero,zero_add] at he
      obtain ⟨W,hpw,hwu,hw⟩ := Finset.exists_subsuperset_card_eq hp
        (show P.card ≤ r by omega) hr.le
      exact ⟨W,hwu,hw,fun _ => hpw⟩
    · obtain ⟨W,_,hwu,hw⟩ := Finset.exists_subsuperset_card_eq
        (Finset.empty_subset U) (by simp : (∅ : Finset β).card ≤ r) hr.le
      exact ⟨W,hwu,hw,fun h => (hq h).elim⟩
  obtain ⟨W,hsub,hw,hq⟩ := select
  let f := fun v => if v ∈ W then q+1 else q
  have sums : ∀ (M : Type) [AddCommMonoid M] (g : ℕ → M),
      ∑ v ∈ U, g (f v) = (U.card-r) • g q + r • g (q+1) := by
    intro M _ g
    have hs := Finset.sum_sdiff (f := fun v => g (f v)) hsub
    have h1 : (∑ v ∈ U \ W, g (f v)) = ∑ _v ∈ U \ W, g q := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      simp [f,(Finset.mem_sdiff.mp hv).2]
    have h2 : (∑ v ∈ W, g (f v)) = ∑ _v ∈ W, g (q+1) := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      simp [f,hv]
    rw [← hs,h1,h2,Finset.sum_const,Finset.sum_const,Finset.card_sdiff_of_subset hsub,hw]
  refine ⟨f,?_,?_,?_,?_⟩
  · have h := sums ℕ id
    simp only [id_eq,smul_eq_mul,Nat.mul_add,Nat.mul_one] at h
    rw [← Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hr.le, he] at h
    exact h
  · intro v hv
    by_cases h : v ∈ W
    · have hW := Finset.card_pos.mpr (show W.Nonempty from ⟨v,h⟩)
      have hh : q < H := Nat.lt_of_mul_lt_mul_left (show U.card*q < U.card*H by omega)
      simp only [f, if_pos h]
      omega
    · have hh : q ≤ H := Nat.le_of_mul_le_mul_left (show U.card*q ≤ U.card*H by omega) hpos
      simpa [f,h] using hh
  · intro v hv
    by_cases h : q = 0
    · simp [f,hq h hv]
    · unfold f
      split
      · exact Nat.succ_pos _
      · exact Nat.pos_of_ne_zero h
  · simpa only [balance,nsmul_eq_mul] using sums ℝ (weight a)

theorem parts_sum (U P : Finset β) (hp : P ⊆ U) (k : β → ℕ) :
    (∑ v ∈ U, parts P k v) = (∑ v ∈ U, k v) + P.card := by
  unfold parts
  rw [Finset.sum_add_distrib,← Finset.card_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hp]

omit [DecidableEq β] in
private theorem single (sup : Supports U P) (hone : U.card = 1) :
    ∃ v, U = {v} ∧ P = {v} := by
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hone
  have hsize := sup.size
  have he : P = U := Finset.eq_of_subset_of_card_le sup.sub (by omega)
  exact ⟨v,hv,he.trans hv⟩

theorem minimize (ha : a < 0) (sup : Supports U P) {k : β → ℕ}
    (h : Valid U P k H s z) :
    admissible H U.card s z ∧ cost a H U.card s z ≤ actual a U P k := by
  have hs := h.size
  have hp := sup.pos
  have hsize := sup.size
  have hmin : 2 ≤ s := by omega
  by_cases hone : U.card = 1
  · obtain ⟨v,hU,hP⟩ := single sup hone
    subst U P
    have hc := h.cap v (by simp)
    have hm := h.mark
    simp only [parts, Finset.mem_singleton, if_true] at hc
    simp [parts] at hm
    simp only [Finset.sum_singleton] at hs
    rw [admissible,cost,if_pos hone,if_pos hone]
    refine ⟨⟨hmin,by omega,fun hz => by have hh := hm hz; omega⟩,?_⟩
    have he : s = k v + 1 + 1 := by omega
    simp [actual,parts,weight,he]
  have hP : P.card = 2 := by omega
  have hk : (∑ v ∈ U, parts P k v) = s := by
    rw [parts_sum U P sup.sub k,hP]; omega
  have hcap := Finset.sum_le_card_nsmul _ _ _ h.cap
  rw [hk,smul_eq_mul] at hcap
  rw [admissible,cost,if_neg hone,if_neg hone]
  by_cases hz : z = true
  · obtain ⟨v,hv,he⟩ := h.mark hz
    have hl : H+1 ≤ s := by
      have h1 := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hv
      unfold parts at he
      split at he <;> omega
    refine ⟨⟨hmin,hcap,fun _ => hl⟩, ?_⟩
    have ht := Finset.sum_erase_add U (parts P k) hv
    rw [hk,he] at ht
    have hh := Finset.card_erase_of_mem hv
    have hb := balance_le ha (U := U.erase v) (s := s-H) (by omega) (parts P k) (by omega)
    rw [hh] at hb
    rw [if_pos hz, actual, ← Finset.sum_erase_add U _ hv, he, add_comm (weight a H)]
    exact add_le_add hb le_rfl
  · rw [if_neg hz]
    exact ⟨⟨hmin,hcap,fun h' => (hz h').elim⟩, balance_le ha hp _ hk⟩

private theorem descend (sup : Supports U P) (hP : P.card = 2)
    {f : β → ℕ} (hs : (∑ v ∈ U, f v) = s)
    (hc : ∀ v ∈ U, f v ≤ H) (hp : ∀ v ∈ P, 1 ≤ f v)
    (hz : z = true → ∃ v ∈ U, f v = H)
    (he : (∑ v ∈ U, weight a (f v)) = cost a H U.card s z) :
    ∃ k : β → ℕ, Valid U P k H s z ∧ actual a U P k = cost a H U.card s z := by
  let k := fun v => f v - if v ∈ P then 1 else 0
  have h : parts P k = f := by
    funext v
    by_cases hv : v ∈ P
    · simp [parts,k,hv,Nat.sub_add_cancel (hp v hv)]
    · simp [parts,k,hv]
  have hsum := parts_sum U P sup.sub k
  rw [h,hs,hP] at hsum
  exact ⟨k,⟨by omega, by rw [h]; exact hc, by rw [h]; exact hz⟩, by rw [actual,h,he]⟩

/-- Every numerical row has an assignment to *this* set of vertices,
keeping the specified arms. This allows the levels to be composed. -/
theorem realize_row (a : ℝ) (hH : 1 ≤ H) (sup : Supports U P)
    (h : admissible H U.card s z) :
    ∃ k : β → ℕ, Valid U P k H s z ∧ actual a U P k = cost a H U.card s z := by
  obtain ⟨hmin,hh⟩ := h
  have hpos := sup.pos
  have hsize := sup.size
  by_cases hone : U.card = 1
  · obtain ⟨v,hU,hP⟩ := single sup hone
    subst U P
    rw [if_pos hone] at hh
    refine ⟨fun _ => s-2,⟨?_,?_,?_⟩,?_⟩
    · rw [Finset.sum_singleton]; omega
    · intro w hw
      simp only [parts,if_pos hw]
      omega
    · intro hz
      have hh' := hh.2 hz
      refine ⟨v,by simp,?_⟩
      simp only [parts,Finset.mem_singleton,if_true]
      omega
    · have he : s-2+1+1 = s := by omega
      rw [cost,if_pos hone,actual,Finset.sum_singleton]
      simp only [weight,parts,Finset.mem_singleton,if_true,← Nat.cast_add_one,he]
  have hP : P.card = 2 := by omega
  rw [if_neg hone] at hh
  by_cases hz : z = true
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    have hu := sup.sub hv
    have hcm := Finset.card_erase_of_mem hu
    have hcp := Finset.card_erase_of_mem hv
    have hs := hh.2 hz
    have hroom : s-H ≤ (U.erase v).card * H := by
      have he : U.card * H = (U.erase v).card * H + H := by
        rw [← Nat.succ_mul]
        congr 1; omega
      omega
    have hsub : P.erase v ⊆ U.erase v := by
      intro u huv
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp huv).1, sup.sub (Finset.mem_erase.mp huv).2⟩
    obtain ⟨g,hg,hcap,hp,he⟩ := fill a (by omega) hsub (by omega) hroom
    let f := fun u => if u = v then H else g u
    have hfv : f v = H := by simp [f]
    have hf : ∀ u ∈ U.erase v, f u = g u := by
      intro u hm; simp [f,(Finset.mem_erase.mp hm).1]
    refine descend (f := f) sup hP ?_ ?_ ?_ (fun _ => ⟨v,hu,hfv⟩) ?_
    · rw [← Finset.sum_erase_add U _ hu, Finset.sum_congr rfl hf,hg,hfv]
      omega
    · intro u hm
      by_cases hv' : u = v
      · rw [hv',hfv]
      · have hm' := Finset.mem_erase.mpr ⟨hv',hm⟩
        rw [hf _ hm']
        exact hcap _ hm'
    · intro u hm
      by_cases hv' : u = v
      · rw [hv',hfv]; exact hH
      · rw [hf _ (Finset.mem_erase.mpr ⟨hv',sup.sub hm⟩)]
        exact hp _ (Finset.mem_erase.mpr ⟨hv',hm⟩)
    · have hf' : (∑ u ∈ U.erase v, weight a (f u)) = ∑ u ∈ U.erase v, weight a (g u) :=
        Finset.sum_congr rfl (fun u hu' => congrArg (weight a) (hf _ hu'))
      rw [← Finset.sum_erase_add U _ hu,hfv,hf',he,hcm,cost,if_neg hone,if_pos hz, add_comm]
  · obtain ⟨f,hs,hc,hp,he⟩ := fill a hpos sup.sub (by omega) hh.1
    refine descend sup hP hs hc hp (fun h => (hz h).elim) ?_
    rw [he,cost,if_neg hone,if_neg hz]

end
end TreeExtrema.Rows

/-! ## 10. The center and the level decomposition -/

/-!
The intrinsic level of a vertex is its eccentricity minus the radius.
The diameter supplies two vertices at each positive level. Every other
vertex in the next level is an off-spine child of exactly one parent.
-/
namespace TreeExtrema.Levels
open Geometry Reduction Spine Shape Rows
noncomputable section
variable {α : Type} [DecidableEq α]
variable {A U : Finset (List α)} {r u v : List α} {h δ i j : ℕ}

structure Axis (r : List α) (h δ : ℕ) : Prop where
  length : r.length = 2*h + δ
  parity : δ ≤ 1
  positive : 1 ≤ h

def arms (r : List α) (h δ i : ℕ) : Finset (List α) :=
  {r.take (h-i), r.take (h+δ+i)}

def layer (A : Finset (List α)) (r : List α) (h δ i : ℕ) :=
  A.filter (fun v => ecc r v = h+δ+i)

def side (r v : List α) := shared v r < v.length

theorem side_iff (r v : List α) : side r v ↔ v ≠ r.take v.length := by
  constructor
  · intro ho he
    have hv : v.length ≤ r.length := by
      have hh := congrArg List.length he
      rw [List.length_take] at hh
      omega
    have hk := (overlap v r v.length).mpr ⟨le_rfl,hv,by rw [List.take_length]; exact he⟩
    exact (not_lt_of_ge hk) ho
  · intro hn
    have hv := (bounds v r).1
    unfold side
    by_contra hc
    exact hn (identify (by omega))

theorem side_append (r v : List α) (k : α) (ho : side r (v ++ [k])) :
    shared (v ++ [k]) r = shared v r ∧ ecc r (v ++ [k]) = ecc r v + 1 := by
  unfold side at ho
  have he : shared (v ++ [k]) r ≤ v.length := by
    rw [List.length_append,List.length_singleton] at ho
    omega
  have hp := same_place (r := r) (u := v ++ [k]) rfl (i := v.length) (by simp) he
  rw [List.take_left] at hp
  have hb := bounds v r
  have dz : ∀ w : List α, Geometry.dist w [] = w.length := by
    intro w; cases w <;> simp [Geometry.dist,shared]
  refine ⟨hp.symm,?_⟩
  rw [ecc,ecc,dz,dz]
  simp only [Geometry.dist,List.length_append,List.length_singleton,← hp]
  omega

theorem arm_size (ax : Axis r h δ) (hi : i ≤ h) :
    (arms r h δ i).card = if i = 0 then 1+δ else 2 := by
  have hl := ax.length
  have hd := ax.parity
  by_cases he : h-i = h+δ+i
  · have hz : i = 0 := by omega
    have hδ : δ = 0 := by omega
    simp [arms,hz,hδ]
  · have hn : r.take (h-i) ≠ r.take (h+δ+i) := by
      intro e
      have heq := congrArg List.length e
      simp only [List.length_take] at heq
      omega
    rw [arms,Finset.card_pair hn]
    split <;> omega

theorem arm_info (ax : Axis r h δ) (hi : i ≤ h) (hu : u ∈ arms r h δ i) :
    ¬ side r u ∧ ecc r u = h+δ+i := by
  have hl := ax.length
  simp only [arms,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · have hj : h-i ≤ r.length := by omega
    rw [side,prefix_shared r hj,spine_ecc r hj,List.length_take,positionE]
    omega
  · have hj : h+δ+i ≤ r.length := by omega
    rw [side,prefix_shared r hj,spine_ecc r hj,List.length_take,positionE]
    omega

theorem spine_level (ax : Axis r h δ) (hE : ecc r u = h+δ+i) (ho : ¬side r u) :
    u ∈ arms r h δ i := by
  have hl := ax.length
  have he : u = r.take u.length := by
    exact of_not_not ((side_iff r u).not.mp ho)
  have hh := bounds u r
  unfold side at ho
  have hs : ecc r u = positionE r.length u.length :=
    (congrArg (ecc r) he).trans (spine_ecc r (by omega))
  unfold positionE at hs
  have hm : u.length = h-i ∨ u.length = h+δ+i := by omega
  simp only [arms, Finset.mem_insert,Finset.mem_singleton]
  rcases hm with e|e
  · exact Or.inl (he.trans (congrArg (fun j => r.take j) e))
  · exact Or.inr (he.trans (congrArg (fun j => r.take j) e))

theorem arms_in (ax : Axis r h δ) (T : Diametral (vertices A) r) (hi : i ≤ h) :
    arms r h δ i ⊆ layer A r h δ i := by
  intro u hu
  refine Finset.mem_filter.mpr ⟨?_,(arm_info ax hi hu).2⟩
  simp only [arms,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl <;> exact trunk T _

theorem radius_le (ax : Axis r h δ) (u : List α) : h+δ ≤ ecc r u := by
  have hb := bounds u r
  have hl := ax.length
  have hd := ax.parity
  have hz : Geometry.dist u [] = u.length := by cases u <;> simp [Geometry.dist, shared]
  rw [ecc,hz,Geometry.dist]
  omega

theorem ecc_le (T : Diametral (vertices A) r) (hu : u ∈ A) : ecc r u ≤ r.length := by
  have hz : vertices A [] := by simpa using T.prefixes _ T.last 0
  exact max_le (T.bound _ hu _ hz) (T.bound _ hu _ T.last)

theorem level_of (ax : Axis r h δ) (T : Diametral (vertices A) r) (hu : u ∈ A) :
    ∃ i ≤ h, u ∈ layer A r h δ i := by
  have hl := ax.length
  have h1 := radius_le ax u
  have h2 := ecc_le T hu
  exact ⟨ecc r u - (h+δ),by omega,Finset.mem_filter.mpr ⟨hu,by omega⟩⟩

theorem side_parent (T : Diametral (vertices A) r) (hu : u ∈ A) (ho : side r u) :
    ∃ v ∈ A, ∃ k, u = v ++ [k] := by
  have h0 : 1 ≤ u.length := by unfold side at ho; omega
  have he : (u.take (u.length - 1)).length = u.length - 1 := by simp
  refine ⟨u.take (u.length-1),T.prefixes _ hu _,?_⟩
  exact edge_test.mpr (by rw [he]; exact ⟨by omega,rfl⟩)

theorem center (ax : Axis r h δ) (T : Diametral (vertices A) r) :
    layer A r h δ 0 = arms r h δ 0 := by
  apply Finset.Subset.antisymm _ (arms_in ax T (Nat.zero_le _))
  intro u hu
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
  apply spine_level ax he
  intro ho
  obtain ⟨v,_,k,rfl⟩ := side_parent T hm ho
  have h1 := (side_append r v k ho).2
  have h2 := radius_le ax v
  omega

theorem arm_support (ax : Axis r h δ) (hi : i ≤ h) (hp : arms r h δ i ⊆ U)
    (h0 : i = 0 → U = arms r h δ i) : Supports U (arms r h δ i) := by
  have hh := arm_size ax hi
  have hd := ax.parity
  have hl := Finset.card_le_card hp
  by_cases hz : i = 0
  · rw [if_pos hz] at hh
    have he := congrArg Finset.card (h0 hz)
    exact ⟨hp,by omega,by omega⟩
  · rw [if_neg hz] at hh
    exact ⟨hp,by omega,by omega⟩

def grow (P U : Finset (List α)) (f : List α → Finset α) :=
  P ∪ U.biUnion (fun v => leaves v (f v))

theorem grow_iff {P : Finset (List α)} {f : List α → Finset α} :
    u ∈ grow P U f ↔ u ∈ P ∨ ∃ v ∈ U, ∃ k ∈ f v, u = v ++ [k] := by
  simp only [grow,Finset.mem_union,Finset.mem_biUnion,leaves, Finset.mem_image]
  constructor
  · rintro (h|⟨v,hv,k,hk,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v,hv,k,hk,he.symm⟩
  · rintro (h|⟨v,hv,k,hk,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v,hv,k,hk,he.symm⟩

theorem grow_size (ax : Axis r h δ) (hi : i < h) (f : List α → Finset α)
    (hs : ∀ v ∈ U, ∀ k ∈ f v, side r (v ++ [k])) :
    (grow (arms r h δ (i+1)) U f).card = 2 + ∑ v ∈ U, (f v).card := by
  have hd : Disjoint (arms r h δ (i+1)) (U.biUnion (fun v => leaves v (f v))) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v,hvm,he⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
    exact (arm_info ax hi hu).1 (hs v hvm k hk)
  have hh : (↑U : Set (List α)).PairwiseDisjoint (fun v => leaves v (f v)) := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro u hv hw
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp hw
    exact hne (List.append_singleton_inj.mp he).1.symm
  rw [grow,Finset.card_union_of_disjoint hd, Finset.card_biUnion hh,
    arm_size ax hi, if_neg (Nat.succ_ne_zero _)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro v _
  exact Finset.card_image_of_injective _ (fun _ _ he => (List.append_singleton_inj.mp he).2)

variable [Fintype α]

def offLabels (A : Finset (List α)) (r v : List α) :=
  (labels A v).filter (fun k => shared (v ++ [k]) r < (v ++ [k]).length)

def extras (A : Finset (List α)) (r v : List α) := (offLabels A r v).card

theorem off_iff {k : α} : k ∈ offLabels A r u ↔ u ++ [k] ∈ A ∧ side r (u ++ [k]) := by
  rw [offLabels,Finset.mem_filter,label]; rfl

theorem next_layer (ax : Axis r h δ) (T : Diametral (vertices A) r) (hi : i < h) :
    layer A r h δ (i+1) = grow (arms r h δ (i+1)) (layer A r h δ i) (offLabels A r) := by
  ext u
  rw [grow_iff]
  constructor
  · intro hu
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hu
    by_cases ho : side r u
    · obtain ⟨v,hv,k,rfl⟩ := side_parent T hm ho
      have hc := (side_append r v k ho).2
      exact Or.inr ⟨v, Finset.mem_filter.mpr ⟨hv,by omega⟩, k,
        off_iff.mpr ⟨hm,ho⟩,rfl⟩
    · exact Or.inl (spine_level ax he ho)
  · rintro (ha|⟨v,hv,k,hk,rfl⟩)
    · exact arms_in ax T hi ha
    · obtain ⟨hm,ho⟩ := off_iff.mp hk
      have he := (Finset.mem_filter.mp hv).2
      have hc := (side_append r v k ho).2
      exact Finset.mem_filter.mpr ⟨hm,by omega⟩

theorem next_size (ax : Axis r h δ) (T : Diametral (vertices A) r) (hi : i < h) :
    (layer A r h δ (i+1)).card = 2 + ∑ v ∈ layer A r h δ i, extras A r v := by
  rw [next_layer ax T hi]
  exact grow_size ax hi _ (fun _ _ _ hk => (off_iff.mp hk).2)

private theorem side_labels (ho : side r v) :
    offLabels A r v = labels A v := by
  ext k
  rw [off_iff,label]
  have hv : side r (v ++ [k]) := by
    unfold side at ho ⊢
    rw [side_child v r k ho,List.length_append,List.length_singleton]
    omega
  exact ⟨fun h => h.1,fun h => ⟨h,hv⟩⟩

private theorem spine_labels (T : Diametral (vertices A) r)
    (hv : ¬ side r v) (hl : v.length < r.length) :
    (labels A v).card = extras A r v + 1 := by
  have hprefix : v = r.take v.length := of_not_not ((side_iff r v).not.mp hv)
  let k := r[v.length]
  have hk : r.take (v.length+1) = v ++ [k] := by
    rw [List.take_succ_eq_append_getElem hl]
    exact congrArg (fun w => w ++ [k]) hprefix.symm
  have hm : k ∈ labels A v := label.mpr (hk ▸ trunk T (v.length+1))
  have hiff : ∀ l, side r (v ++ [l]) ↔ l ≠ k := by
    intro l
    rw [side_iff,List.length_append,List.length_singleton,hk]
    simp
  have he : offLabels A r v = (labels A v).erase k := by
    ext l
    rw [offLabels,Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨(hiff l).mp h.2,h.1⟩,fun h => ⟨h.2,(hiff l).mpr h.1⟩⟩
  have hp := Finset.card_pos.mpr (show (labels A v).Nonempty from ⟨k,hm⟩)
  rw [extras,he,Finset.card_erase_of_mem hm]
  omega

/-- Off-spine children plus two path neighbours on the arms, or plus
one parent elsewhere. This includes the single and double centers. -/
theorem level_degree (ax : Axis r h δ) (T : Diametral (vertices A) r)
    (hi : i < h) (hv : v ∈ layer A r h δ i) :
    degree A v = parts (arms r h δ i) (extras A r) v + 1 := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
  have hl := ax.length
  have hv0 : v ≠ [] := by
    intro e
    rw [e] at he
    simp [ecc,Geometry.dist,shared] at he
    omega
  have hvD : v.length < r.length := by
    have dz : Geometry.dist v [] = v.length := by cases v <;> simp [Geometry.dist,shared]
    rw [ecc,dz] at he
    omega
  rw [degree, if_neg hv0,parts]
  by_cases ho : side r v
  · have hh : v ∉ arms r h δ i := fun h => (arm_info ax hi.le h).1 ho
    rw [if_neg hh,extras,side_labels ho,add_zero]
  · rw [if_pos (spine_level ax he ho),spine_labels T ho hvD]

private theorem first_degree (T : Diametral (vertices A) r) (hr : 0 < r.length) :
    degree A [] = 1 := by
  have hs := spine_labels T (v := []) (by simp [side]) hr
  have he : offLabels A r [] = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hm,ho⟩ := off_iff.mp hk
    have hb := depth_limits T hm
    unfold side at ho
    simp only [List.nil_append,List.length_singleton] at hb ho
    omega
  rw [degree,hs,extras,he]; simp

theorem last_degree (ax : Axis r h δ) (T : Diametral (vertices A) r)
    (hv : v ∈ layer A r h δ h) : degree A v = 1 := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
  have hl := ax.length
  have hp := ax.positive
  by_cases hv0 : v = []
  · rw [hv0]; exact first_degree T (by omega)
  have hn : labels A v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    have ht := label.mp hk
    by_cases ho : side r v
    · have hc : side r (v ++ [k]) := by
        unfold side at ho ⊢
        rw [side_child v r k ho,List.length_append,List.length_singleton]
        omega
      have he' := (side_append r v k hc).2
      have hmax := ecc_le T ht
      omega
    · have hv' := spine_level ax he ho
      have hlen : v.length < r.length := by
        have hmax := (depth_limits T ht).1
        rw [List.length_append,List.length_singleton] at hmax
        omega
      simp only [arms,Finset.mem_insert,Finset.mem_singleton,Nat.sub_self,
        List.take_zero] at hv'
      rcases hv' with h|h
      · exact hv0 h
      · rw [h,List.length_take] at hlen
        omega
  simp [degree,hv0,hn]

end
end TreeExtrema.Levels

/-! ## 11. The bound from a marked level profile -/

/-!
Extraction of an admissible marked profile from any finite word tree.
The only positional mark is the level at which the prescribed maximum
degree is forced. Other levels may also attain it.
-/
namespace TreeExtrema.ProfilesDP
open Geometry Reduction Spine Shape Levels Rows
noncomputable section

structure Plan where
  h : ℕ
  δ : ℕ
  j : ℕ
  m : ℕ → ℕ

def flag (p : Plan) (i : ℕ) := decide (i = p.j)

structure Eligible (n H : ℕ) (p : Plan) : Prop where
  positive : 1 ≤ p.h
  parity : p.δ ≤ 1
  mark : p.j < p.h
  first : p.m 0 = 1+p.δ
  wide : ∀ i, 1 ≤ i → i ≤ p.h → 2 ≤ p.m i
  order : ∑ i ∈ Finset.range (p.h+1), p.m i = n
  row : ∀ i, i < p.h → admissible H (p.m i) (p.m (i+1)) (flag p i)
  stop : ∀ i, p.h < i → p.m i = 0

def value (a b : ℝ) (H : ℕ) (p : Plan) :=
  (∑ i ∈ Finset.range p.h, cost a H (p.m i) (p.m (i+1)) (flag p i) *
    ((p.h + p.δ + i : ℕ) : ℝ)^b) +
    (p.m p.h : ℝ) * ((p.h+p.δ+p.h : ℕ) : ℝ)^b

variable {α : Type} [DecidableEq α]
variable {A : Finset (List α)} {r : List α} {h δ i H n : ℕ} {p : Plan} {a b : ℝ}

def widths (A : Finset (List α)) (r : List α) (h δ i : ℕ) :=
  (layer A r h δ i).card

theorem by_level {M : Type} [AddCommMonoid M]
    (ax : Axis r h δ) (T : Diametral (vertices A) r) (f : List α → M) :
    (∑ u ∈ A, f u) =
      ∑ i ∈ Finset.range (h+1), ∑ u ∈ layer A r h δ i, f u := by
  let g := fun v => ecc r v - (h+δ)
  have hm : ∀ u ∈ A, g u ∈ Finset.range (h+1) := by
    intro u hu
    have he := ecc_le T hu
    have hd := ax.length
    rw [Finset.mem_range]
    unfold g
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) hm f]
  apply Finset.sum_congr rfl
  intro j _
  have he : A.filter (fun v => g v = j) = layer A r h δ j := by
    apply Finset.filter_congr
    intro v _
    have h₁ := radius_le ax v
    unfold g
    omega
  rw [he]

theorem count_levels (ax : Axis r h δ) (T : Diametral (vertices A) r) :
    ∑ i ∈ Finset.range (h+1), widths A r h δ i = A.card := by
  simpa [widths] using (by_level ax T (fun _ => (1 : ℕ))).symm

theorem no_more (ax : Axis r h δ) (T : Diametral (vertices A) r) (hi : h < i) :
    widths A r h δ i = 0 := by
  rw [widths, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
  have hu := ecc_le T hm
  have hd := ax.length
  omega

variable [Fintype α]

def charge (a : ℝ) (A : Finset (List α)) (r : List α) (h δ i : ℕ) :=
  ∑ u ∈ layer A r h δ i, (degree A u : ℝ)^a

theorem charge_eq (ax : Axis r h δ) (T : Diametral (vertices A) r) (hi : i < h)
    (a : ℝ) : charge a A r h δ i =
      actual a (layer A r h δ i) (arms r h δ i) (extras A r) := by
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [level_degree ax T hi hu, Allocation.weight,Nat.cast_add,Nat.cast_one]

theorem evaluate_levels (ax : Axis r h δ) (T : Diametral (vertices A) r) (a b : ℝ) :
    index a b A r =
      (∑ i ∈ Finset.range h, charge a A r h δ i * ((h+δ+i : ℕ) : ℝ)^b) +
        (widths A r h δ h : ℝ)*((h+δ+h : ℕ) : ℝ)^b := by
  have hs : ∀ i, (∑ v ∈ layer A r h δ i, term a b A r v) =
      charge a A r h δ i * ((h+δ+i : ℕ) : ℝ)^b := by
    intro i
    rw [charge, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [term, (Finset.mem_filter.mp hv).2]
  have ht : charge a A r h δ h = (widths A r h δ h : ℝ) := by
    calc
      _ = ∑ _v ∈ layer A r h δ h, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [last_degree ax T hv,Nat.cast_one,Real.one_rpow]
      _ = _ := by simp [widths]
  rw [index,by_level ax T,Finset.sum_range_succ,hs,ht]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun i _ => hs i))

theorem choose_axis (T : Diametral (vertices A) r)
    (hH : 1 ≤ H) (hΔ : ExactDegree A (H+1)) : ∃ h δ, Axis r h δ := by
  have hpos := positive_diameter T hΔ (by omega)
  have hD : 2 ≤ r.length := by
    by_contra hh
    have hc : Caterpillar A r := by
      apply shallow
      intro u hu
      have hl := depth_limits T hu
      omega
    have he : ExactDegree A (H-1+2) := by
      rw [show H-1+2 = H+1 by omega]
      exact hΔ
    obtain ⟨j,hj,_⟩ := ((exact_iff T hc hpos (H-1)).mp he).2
    have hi := Finset.mem_Ico.mp hj
    omega
  exact ⟨r.length/2,r.length%2,by constructor <;> omega⟩

theorem extract (T : Diametral (vertices A) r)
    (hH : 1 ≤ H) (hΔ : ExactDegree A (H+1)) (ha : a < 0) (b : ℝ) :
    ∃ p, Eligible A.card H p ∧ value a b H p ≤ index a b A r := by
  obtain ⟨h,δ,ax⟩ := choose_axis T hH hΔ
  obtain ⟨v,hv,hd⟩ := hΔ.2
  obtain ⟨j,hj,hmem⟩ := level_of ax T hv
  have hmark : j < h := by
    by_contra h'
    have he : j = h := by omega
    subst j
    have hm := last_degree ax T hmem
    omega
  let p : Plan := ⟨h,δ,j,widths A r h δ⟩
  have hrow : ∀ i, i < h →
      admissible H (p.m i) (p.m (i+1)) (flag p i) ∧
      cost a H (p.m i) (p.m (i+1)) (flag p i) ≤ charge a A r h δ i := by
    intro i hi
    have sup := arm_support ax hi.le (arms_in ax T hi.le) (by
      intro he; subst i; exact center ax T)
    rw [charge_eq ax T hi]
    apply minimize ha sup
    refine ⟨next_size ax T hi,?_,?_⟩
    · intro u hu
      have he := level_degree ax T hi hu
      have hm := hΔ.1 _ (Finset.mem_filter.mp hu).1
      omega
    · intro hz
      have he : i = j := of_decide_eq_true hz
      subst i
      refine ⟨v,hmem,?_⟩
      have hv' := level_degree ax T hmark hmem
      omega
  have hp : Eligible A.card H p := by
    refine ⟨ax.positive,ax.parity,hmark,?_,?_,count_levels ax T,fun i hi => (hrow i hi).1,
      fun _ hi => no_more ax T hi⟩
    · change (layer A r h δ 0).card = 1+δ
      rw [center ax T,arm_size ax (Nat.zero_le _),if_pos rfl]
    · intro i hi hi'
      have hm := Finset.card_le_card (arms_in ax T hi')
      rw [arm_size ax hi',if_neg (by omega)] at hm
      exact hm
  refine ⟨p,hp,?_⟩
  rw [evaluate_levels ax T,value]
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hrow i (Finset.mem_range.mp hi)).2
    (Real.rpow_nonneg (Nat.cast_nonneg _) b)

/-- A row on the actual vertex set realizes the numerical cost. -/
def matchesRow (a : ℝ) (H : ℕ) (p : Plan) (r : List α) (i : ℕ)
    (U : Finset (List α)) (k : List α → ℕ) : Prop :=
  Valid U (arms r p.h p.δ i) k H (p.m (i+1)) (flag p i) ∧
  actual a U (arms r p.h p.δ i) k = cost a H (p.m i) (p.m (i+1)) (flag p i)

/-- Read all constraints and the full score back from the realized rows. -/
theorem read_back (ax : Axis r p.h p.δ) (T : Diametral (vertices A) r)
    (hp : Eligible n H p)
    (hw : ∀ i, i ≤ p.h → widths A r p.h p.δ i = p.m i)
    (hc : ∀ i, i < p.h → matchesRow a H p r i (layer A r p.h p.δ i) (extras A r)) (b : ℝ) :
    A.card = n ∧ ExactDegree A (H+1) ∧ index a b A r = value a b H p := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [← count_levels ax T, ← hp.order]
    exact Finset.sum_congr rfl (fun i hi => hw i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  · intro u hu
    obtain ⟨i,hi,hm⟩ := level_of ax T hu
    rcases hi.eq_or_lt with he|hl
    · subst i; rw [last_degree ax T hm]; omega
    · rw [level_degree ax T hl hm]
      exact Nat.succ_le_succ ((hc i hl).1.cap u hm)
  · obtain ⟨v,hv,he⟩ := (hc p.j hp.mark).1.mark (by simp [flag])
    exact ⟨v,(Finset.mem_filter.mp hv).1,by rw [level_degree ax T hp.mark hv,he]⟩
  · rw [evaluate_levels ax T,hw _ le_rfl,value]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [charge_eq ax T h,(hc i h).2]

end
end TreeExtrema.ProfilesDP

/-! ## 12. Realizing all levels in a single tree -/

/-!
Realize an arbitrary admissible center profile in the same model as
the upper bound, rooted at a diameter endpoint. All arm labels are none.
Only the off-spine edges need newly allocated labels.
-/
namespace TreeExtrema.Assemble
open Geometry Reduction Spine Shape Levels Rows ProfilesDP
noncomputable section

abbrev Word (H : ℕ) := List (Letter H)
abbrev Choice (H : ℕ) := ℕ → Finset (Word H) → Word H → ℕ

def axisWord (H : ℕ) (p : Plan) := rod H (2*p.h+p.δ)

def options (H k : ℕ) : Finset (Letter H) :=
  (Finset.univ.filter (fun j : Fin H => j.val < k)).image some

def pair (H : ℕ) (p : Plan) (i : ℕ) := arms (axisWord H p) p.h p.δ i

def stages (p : Plan) {H : ℕ} (pick : Choice H) : ℕ → Finset (Word H)
  | 0 => pair H p 0
  | i+1 => grow (pair H p (i+1)) (stages p pick i)
      (fun v => options H (pick i (stages p pick i) v))

def allWords (p : Plan) {H : ℕ} (pick : Choice H) :=
  (Finset.range (p.h+1)).biUnion (stages p pick)

variable {H n D i j : ℕ} {p : Plan} {U : Finset (Word H)} {pick : Choice H} {a : ℝ}
variable {u v : Word H}

theorem valid_axis (hp : Eligible n H p) :
    Axis (axisWord H p) p.h p.δ := ⟨rod_length _ _,hp.parity,hp.positive⟩

theorem option_count {k : ℕ} (hk : k ≤ H) : (options H k).card = k := by
  rw [options, Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h),
    Fin.card_filter_val_lt,min_eq_right hk]

private theorem some_side (j : Fin H) (w : Word H) (D : ℕ) :
    side (rod H D) (w ++ [some j]) := by
  induction w generalizing D with
  | nil =>
    cases D <;> simp [side, rod,List.replicate_succ,shared]
  | cons x xs ih =>
    cases D with
    | zero => simp [side,rod,shared]
    | succ D =>
      have hh := ih D
      unfold side rod at hh ⊢
      simp only [List.replicate_succ,List.cons_append,shared,List.length_cons]
      split <;> omega

theorem option_side (v : Word H) {k : ℕ} {b : Letter H} (hb : b ∈ options H k) :
    side (axisWord H p) (v ++ [b]) := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  exact some_side j v _

structure Ready (p : Plan) (i : ℕ) (U : Finset (Word H)) : Prop where
  width : U.card = p.m i
  support : pair H p i ⊆ U
  center : i = 0 → U = pair H p i
  eccs : ∀ v ∈ U, ecc (axisWord H p) v = p.h+p.δ+i

def Works (a : ℝ) (p : Plan) (pick : Choice H) : Prop :=
  ∀ i, i < p.h → ∀ U, Ready p i U →
    matchesRow a H p (axisWord H p) i U (pick i U)

theorem select_rows (hp : Eligible n H p) (hH : 1 ≤ H) (a : ℝ) :
    ∃ pick : Choice H, Works a p pick := by
  classical
  have exists_row : ∀ (i : ℕ) (U : Finset (Word H)), ∃ k : Word H → ℕ,
      i < p.h → Ready p i U → matchesRow a H p (axisWord H p) i U k := by
    intro i U
    by_cases hh : i < p.h ∧ Ready p i U
    · obtain ⟨hi,hu⟩ := hh
      have sup := arm_support (valid_axis hp) hi.le hu.support hu.center
      have hm := hp.row i hi
      rw [← hu.width] at hm
      obtain ⟨k,hv,he⟩ := realize_row a hH sup hm
      rw [hu.width] at he
      exact ⟨k,fun _ _ => ⟨hv,he⟩⟩
    · exact ⟨fun _ => 0, fun hi hu => (hh ⟨hi,hu⟩).elim⟩
  let pick : Choice H := fun i U => Classical.choose (exists_row i U)
  exact ⟨pick,fun i hi U hu => Classical.choose_spec (exists_row i U) hi hu⟩

theorem ready (hp : Eligible n H p) (hw : Works a p pick) (hi : i ≤ p.h) :
    Ready p i (stages p pick i) := by
  have ax := valid_axis hp
  induction i with
  | zero =>
    rw [stages]
    refine ⟨?_,Finset.Subset.refl _,fun _ => rfl,?_⟩
    · rw [pair, arm_size ax hi, if_pos rfl, hp.first]
    · exact fun _ hv => (arm_info ax hi hv).2
  | succ i ih =>
    have prev := ih (by omega)
    have row := (hw i hi _ prev).1
    rw [stages]
    refine ⟨?_,Finset.subset_union_left,fun he => (Nat.succ_ne_zero _ he).elim,?_⟩
    · rw [pair, grow_size ax hi _ (fun v _ _ hk => option_side v hk),row.size]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hc := row.cap v hv
      unfold parts at hc
      exact option_count (by omega)
    · intro v hv
      rcases grow_iff.mp hv with hv'|⟨u,hu,k,hk,rfl⟩
      · exact (arm_info ax hi hv').2
      · rw [(side_append _ _ _ (option_side (p := p) u hk)).2,prev.eccs _ hu]
        omega

theorem mem_all : v ∈ allWords p pick ↔ ∃ i ≤ p.h, v ∈ stages p pick i := by
  simp [allWords,Finset.mem_biUnion]

theorem stage_exact (hp : Eligible n H p) (hw : Works a p pick) (hi : i ≤ p.h) :
    layer (allWords p pick) (axisWord H p) p.h p.δ i = stages p pick i := by
  ext v
  rw [layer, Finset.mem_filter,mem_all]
  constructor
  · rintro ⟨⟨j,hj,hv⟩,he⟩
    have hj' := (ready hp hw hj).eccs _ hv
    have h : j = i := by omega
    exact h ▸ hv
  · intro hv
    exact ⟨⟨i,hi,hv⟩,(ready hp hw hi).eccs _ hv⟩

theorem every_prefix (hp : Eligible n H p) (hw : Works a p pick) (j : ℕ) :
    (axisWord H p).take j ∈ allWords p pick := by
  have hd := hp.parity
  have hl := (valid_axis hp).length
  have aux : ∀ t, t ≤ (axisWord H p).length → (axisWord H p).take t ∈ allWords p pick := by
    intro t ht
    by_cases hj : t ≤ p.h
    · have hi : p.h-t ≤ p.h := by omega
      apply mem_all.mpr
      refine ⟨_,hi,(ready hp hw hi).support ?_⟩
      exact Finset.mem_insert.mpr (Or.inl (congrArg (fun k => (axisWord H p).take k) (by omega)))
    · have hi : t-(p.h+p.δ) ≤ p.h := by omega
      apply mem_all.mpr
      refine ⟨_,hi,(ready hp hw hi).support ?_⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (congrArg (fun k => (axisWord H p).take k) (by omega))))
  by_cases hj : j ≤ (axisWord H p).length
  · exact aux j hj
  · rw [List.take_of_length_le (by omega)]
    simpa using aux _ le_rfl

theorem stage_prefix (hp : Eligible n H p) (hw : Works a p pick) (hi : i ≤ p.h)
    (hv : v ∈ stages p pick i) (j : ℕ) : v.take j ∈ allWords p pick := by
  have take_arm : ∀ t w, w ∈ pair H p t → w.take j ∈ allWords p pick := by
    intro t w hm
    simp only [pair,arms,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl <;> rw [List.take_take] <;> exact every_prefix hp hw _
  induction i generalizing v with
  | zero => exact take_arm 0 _ hv
  | succ i ih =>
    have hall := mem_all.mpr (show ∃ k ≤ p.h, v ∈ stages p pick k from ⟨i+1,hi,hv⟩)
    rw [stages] at hv
    rcases grow_iff.mp hv with ha|⟨u,hu,k,_,rfl⟩
    · exact take_arm _ _ ha
    · by_cases hj : j ≤ u.length
      · rw [List.take_append_of_le_length hj]
        exact ih (by omega) hu
      · rwa [List.take_of_length_le (by simp; omega)]

theorem entire_tree (hp : Eligible n H p) (hw : Works a p pick) :
    Diametral (vertices (allWords p pick)) (axisWord H p) := by
  refine from_depths ?_ ?_ ?_
  · simpa using every_prefix hp hw (axisWord H p).length
  · intro v hv j
    obtain ⟨i,hi,hm⟩ := mem_all.mp hv
    exact stage_prefix hp hw hi hm j
  · intro v hv
    obtain ⟨i,hi,hm⟩ := mem_all.mp hv
    have he := (ready hp hw hi).eccs _ hm
    have hl := (valid_axis hp).length
    have hz : Geometry.dist v [] = v.length := by cases v <;> simp [Geometry.dist,shared]
    rw [ecc,hz,Geometry.dist] at he
    omega

theorem reconstructed (hp : Eligible n H p) (hw : Works a p pick)
    (hi : i < p.h) (hv : v ∈ stages p pick i) :
    offLabels (allWords p pick) (axisWord H p) v =
      options H (pick i (stages p pick i) v) := by
  ext k
  rw [off_iff]
  constructor
  · rintro ⟨hm,ho⟩
    have he := (side_append _ _ _ ho).2
    have hu := (ready hp hw hi.le).eccs v hv
    have hn : v ++ [k] ∈ stages p pick (i+1) := by
      rw [← stage_exact hp hw hi]
      exact Finset.mem_filter.mpr ⟨hm,by omega⟩
    rw [stages] at hn
    rcases grow_iff.mp hn with h|⟨u,_,l,hk,hh⟩
    · exact ((arm_info (valid_axis hp) hi h).1 ho).elim
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp hh
      exact hk
  · intro hk
    refine ⟨mem_all.mpr ⟨i+1,hi,?_⟩,option_side v hk⟩
    rw [stages]
    exact grow_iff.mpr (Or.inr ⟨v,hv,k,hk,rfl⟩)

theorem matching (hp : Eligible n H p) (hw : Works a p pick) (hi : i < p.h) :
    matchesRow a H p (axisWord H p) i
      (layer (allWords p pick) (axisWord H p) p.h p.δ i) (extras (allWords p pick) (axisWord H p)) := by
  rw [stage_exact hp hw hi.le]
  have hv := hw i hi _ (ready hp hw hi.le)
  let k := pick i (stages p pick i)
  let f := extras (allWords p pick) (axisWord H p)
  let P := pair H p i
  let U := stages p pick i
  have he : ∀ v ∈ U, f v = k v := by
    intro v h
    have hc := hv.1.cap v h
    unfold parts at hc
    have hkh : k v ≤ H := by unfold k; omega
    unfold f extras
    rw [reconstructed hp hw hi h, option_count hkh]
  have hc : ∀ v ∈ U, parts P f v = parts P k v := by
    intro v h
    rw [parts,parts,he v h]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact hv.1.size.trans (congrArg (2 + ·) (Finset.sum_congr rfl (fun v h => (he v h).symm)))
  · exact fun v h => (hc v h).le.trans (hv.1.cap v h)
  · intro hz
    obtain ⟨v,h,hm⟩ := hv.1.mark hz
    exact ⟨v,h,(hc v h).trans hm⟩
  · exact Eq.trans (Finset.sum_congr rfl (fun v h => congrArg (Allocation.weight a) (hc v h))) hv.2

/-- Any admissible level sizes, mark, and parity give a genuine tree
of the designated order and exact maximum degree, with the stated score. -/
theorem realize_profile (hp : Eligible n H p) (hH : 1 ≤ H) (a b : ℝ) :
    ∃ (A : Finset (Word H)) (r : Word H), Diametral (vertices A) r ∧
      r.length = 2*p.h+p.δ ∧ A.card = n ∧ ExactDegree A (H+1) ∧
      index a b A r = value a b H p := by
  obtain ⟨pick,hw⟩ := select_rows hp hH a
  have ax := valid_axis hp
  have ht := entire_tree hp hw
  have he : ∀ i, i ≤ p.h →
      widths (allWords p pick) (axisWord H p) p.h p.δ i = p.m i := by
    intro i hi
    rw [widths,stage_exact hp hw hi]
    exact (ready hp hw hi).width
  exact ⟨_,_,ht,ax.length,read_back ax ht hp he (fun i hi => matching hp hw hi) b⟩

end
end TreeExtrema.Assemble

/-! ## 13. The finite minimum and its attainment -/

/-!
A finite minimum over numerical level profiles. The encoding uses
bounded natural numbers for the height, parity, mark and level sizes.
The proofs apply to every finite alphabet for the tree words.
-/
namespace TreeExtrema.Lower
open Geometry Reduction Spine Shape Levels Rows ProfilesDP Assemble
noncomputable section

abbrev Box (n : ℕ) :=
  Fin (n+1) × Fin (n+1) × Fin (n+1) × (Fin (n+1) → Fin (n+1))

def decode (n : ℕ) (b : Box n) : Plan :=
  ⟨b.1.val, b.2.1.val, b.2.2.1.val,
    fun i => if h : i < n+1 then (b.2.2.2 ⟨i,h⟩).val else 0⟩

variable {H n c i : ℕ} {p : Plan} {a b : ℝ}

theorem bounded (hp : Eligible n H p) : p.h+1 ≤ n ∧ ∀ i, p.m i ≤ n := by
  constructor
  · have hh : ∀ i ∈ Finset.range (p.h+1), 1 ≤ p.m i := by
      intro i hi
      by_cases he : i = 0
      · rw [he,hp.first]; omega
      · exact le_trans (by decide) (hp.wide i (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have hs := Finset.sum_le_sum hh
    rw [hp.order] at hs
    simpa using hs
  · intro i
    by_cases h : i ≤ p.h
    · have hi : i ∈ Finset.range (p.h+1) := Finset.mem_range.mpr (by omega)
      have h' := Finset.single_le_sum (f := p.m) (fun _ _ => Nat.zero_le _) hi
      rwa [hp.order] at h'
    · rw [hp.stop i (by omega)]; omega

theorem encodable (hp : Eligible n H p) : ∃ w : Box n, decode n w = p := by
  obtain ⟨hh,hm⟩ := bounded hp
  have hj := hp.mark
  have hd := hp.parity
  let f := fun i : Fin (n+1) => (⟨p.m i.val,by have h := hm i.val; omega⟩ : Fin (n+1))
  refine ⟨⟨⟨p.h,by omega⟩,⟨p.δ,by omega⟩,⟨p.j,by omega⟩,f⟩,?_⟩
  unfold decode
  change Plan.mk p.h p.δ p.j (fun i => if _hi : i < n+1 then p.m i else 0) = p
  have hf : (fun i => if _hi : i < n+1 then p.m i else 0) = p.m := by
    funext i
    split
    · rfl
    · exact (hp.stop i (by omega)).symm
  rw [hf]

theorem finite_minimum {q : Plan} (hq : Eligible n H q) (a b : ℝ) :
    ∃ p, Eligible n H p ∧ ∀ t, Eligible n H t →
      ProfilesDP.value a b H p ≤ ProfilesDP.value a b H t := by
  classical
  let boxes := (Finset.univ : Finset (Box n)).filter (fun w => Eligible n H (decode n w))
  have mem : ∀ w, w ∈ boxes ↔ Eligible n H (decode n w) := by simp [boxes]
  obtain ⟨w,hw⟩ := encodable hq
  have hne : boxes.Nonempty := ⟨w, (mem w).mpr (hw.symm ▸ hq)⟩
  obtain ⟨u,hu,hle⟩ := Finset.exists_min_image boxes
    (fun v => ProfilesDP.value a b H (decode n v)) hne
  refine ⟨decode n u,(mem u).mp hu,?_⟩
  intro t ht
  obtain ⟨v,hv⟩ := encodable ht
  exact hv ▸ hle v ((mem v).mpr (hv.symm ▸ ht))

theorem has_plan (hn : H+2 ≤ n) (hH : 1 ≤ H) (ha : a < 0) (b : ℝ) :
    ∃ p, Eligible n H p := by
  obtain ⟨D,hf,_⟩ := Upper.best_diameter a b (c := H-1) (n := n) (by omega)
  obtain ⟨A,r,ht,hm,hdeg,_⟩ := Upper.attained a b hf
  have he : ExactDegree A (H+1) := by rw [show H+1 = H-1+2 by omega]; exact hdeg
  obtain ⟨q,hq,_⟩ := extract ht hH he ha b
  exact ⟨q,hm ▸ hq⟩

/-- The finite profile formula is a sharp lower bound. Its minimizing
profile depends only on the parameters, and its witness has the exact
order, maximum degree and index required. -/
theorem sharp_lower (hn : H+2 ≤ n) (hH : 1 ≤ H) (ha : a < 0) (b : ℝ) :
    ∃ p, Eligible n H p ∧
      (∀ q, Eligible n H q → ProfilesDP.value a b H p ≤ ProfilesDP.value a b H q) ∧
      (∀ (α : Type) [DecidableEq α] [Fintype α] (A : Finset (List α)) (r : List α),
        Diametral (vertices A) r → A.card = n → ExactDegree A (H+1) →
        ProfilesDP.value a b H p ≤ index a b A r) ∧
      (∃ (F : Finset (Word H)) (u : Word H), Diametral (vertices F) u ∧
        u.length = 2*p.h+p.δ ∧ F.card = n ∧ ExactDegree F (H+1) ∧
        index a b F u = ProfilesDP.value a b H p) := by
  obtain ⟨t,ht⟩ := has_plan hn hH ha b
  obtain ⟨q,hq,hmin⟩ := finite_minimum ht a b
  refine ⟨q,hq,hmin,?_,realize_profile hq hH a b⟩
  intro α _ _ A r hT hm hΔ
  obtain ⟨p,hp,hle⟩ := extract hT hH hΔ ha b
  rw [hm] at hp
  exact (hmin p hp).trans hle

end
end TreeExtrema.Lower

/-! ## 14. Combining the bounds in the word representation -/

/-!
The two finite sharp inequalities side by side, including the path case
and the exceptional tree of order two. The expression 'c+2' is the
prescribed maximum degree. Word trees use a root at a diameter endpoint.
-/
namespace TreeExtrema.Bounds
open Geometry Reduction Spine Shape Levels ProfilesDP Assemble
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]
variable {A : Finset (List α)} {r : List α} {n c : ℕ} {a b : ℝ}

/-- Maximum degree one forces the single edge. -/
theorem single_edge (T : Diametral (vertices A) r) (hΔ : ExactDegree A 1) (a b : ℝ) :
    A.card = 2 ∧ index a b A r = 2 := by
  have hr := positive_diameter T hΔ (by decide)
  have hd : r.length = 1 := by
    by_contra h
    have hl : 1 < r.length := by omega
    have hh := hΔ.1 _ (trunk T 1)
    have hi := T.prefixes r T.last 2
    rw [List.take_succ_eq_append_getElem hl] at hi
    have hc := Finset.card_pos.mpr (show (labels A (r.take 1)).Nonempty from
      ⟨_, label.mpr hi⟩)
    have hn : r.take 1 ≠ [] := by
      intro e
      have hl' := congrArg List.length e
      rw [List.length_take,List.length_nil] at hl'
      omega
    rw [degree, if_neg hn] at hh
    omega
  have hc : Caterpillar A r := by
    apply shallow
    intro u hu
    have hh := depth_limits T hu
    omega
  have hI : Spine.interior r.length = ∅ := by simp [Spine.interior,hd]
  rw [count T hr,evaluate T hc hr a b,hI,hd]
  simp

/-- Existence of a tree attaining a proposed value. The vertex alphabet
is allowed to vary. The extrema below also hold for any other alphabet. -/
def Attains (n Δ : ℕ) (a b val : ℝ) : Prop :=
  ∃ (α : Type) (_ : DecidableEq α) (_ : Fintype α) (A : Finset (List α)) (r : List α),
    Diametral (vertices A) r ∧ A.card = n ∧ ExactDegree A Δ ∧ index a b A r = val

/-- For 2 ≤ Δ ≤ n−1 there is a minimizing center profile and a maximizing
diameter. Both are numerical candidates and both are attained by trees. -/
theorem both (hn : c+3 ≤ n) (ha : a < 0) (hb : 0 < b) :
    ∃ (p : Plan) (D : ℕ),
      Eligible n (c+1) p ∧ Upper.feasible n c D ∧
      (∀ q, Eligible n (c+1) q →
        ProfilesDP.value a b (c+1) p ≤ ProfilesDP.value a b (c+1) q) ∧
      (∀ d, Upper.feasible n c d → Upper.value a b n c d ≤ Upper.value a b n c D) ∧
      (∀ (β : Type) [DecidableEq β] [Fintype β] (F : Finset (List β)) (u : List β),
        Diametral (vertices F) u → F.card = n → ExactDegree F (c+2) →
        ProfilesDP.value a b (c+1) p ≤ index a b F u ∧ index a b F u ≤ Upper.value a b n c D) ∧
      Attains n (c+2) a b (ProfilesDP.value a b (c+1) p) ∧
      Attains n (c+2) a b (Upper.value a b n c D) := by
  obtain ⟨p,hp,hmin,hlo,F,u,ht,_,hF,hdeg,he⟩ :=
    Lower.sharp_lower (H := c+1) (n := n) hn (by omega) ha b
  obtain ⟨D,hD,hmax,hup,G,v,hg,hG,hΔ,_,_,hv⟩ := Upper.sharp_upper hn ha hb
  refine ⟨p,D,hp,hD,hmin,hmax,?_,?_,?_⟩
  · intro β _ _ B w hB hsize hcap
    exact ⟨hlo β B w hB hsize hcap,hup β B w hB hsize hcap⟩
  · exact ⟨Letter (c+1), inferInstance, inferInstance, F,u,ht,hF,hdeg,he⟩
  · exact ⟨Letter c,inferInstance,inferInstance,G,v,hg,hG,hΔ,hv⟩

end
end TreeExtrema.Bounds

/-! ## 15. Counting neighbors and constructing walks -/

/-!
From finite prefix codes to the vertices of a graph. This file supplies
the neighbor counts, the edge count, and the exact length of the route
through the longest common prefix. No graph distance is assumed.
-/
namespace TreeExtrema.Codes
open Geometry Reduction Spine Shape
noncomputable section
variable {α V : Type}

def child (x y : List α) : Prop := ∃ k, y = x ++ [k]
def edge (x y : List α) : Prop := child x y ∨ child y x

structure Code (f : V → List α) : Prop where
  inj : Function.Injective f
  root : ∃ v, f v = []
  pref : ∀ v i, ∃ u, f u = (f v).take i

variable {f : V → List α} {x y z : V} {u v : List α}

theorem longer (h : child u v) : v.length = u.length+1 := by
  obtain ⟨k,rfl⟩ := h
  simp

theorem irreflexive (u : List α) : ¬edge u u := by
  rintro (h|h) <;> have hh := longer h <;> omega

theorem unique_parent (h : child u v) {w : List α} (g : child w v) : u = w := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := g
  exact (List.append_singleton_inj.mp (hk.symm.trans hj)).1

theorem parent (C : Code f) (h : f x ≠ []) : ∃ y, child (f y) (f x) := by
  have hl : 0 < (f x).length := List.length_pos_iff.mpr h
  obtain ⟨y,hy⟩ := C.pref x ((f x).length-1)
  have he : (f y).length = (f x).length-1 := by rw [hy,List.length_take]; omega
  exact ⟨y,edge_test.mpr (by rw [he]; exact ⟨by omega,hy.symm⟩)⟩

variable [DecidableEq α]

theorem dist_comm (u v : List α) : Geometry.dist u v = Geometry.dist v u := by
  have he : shared u v = shared v u := by
    have aux : ∀ (x y : List α), shared x y ≤ shared y x := by
      intro x y
      have h := (overlap x y (shared x y)).mp le_rfl
      exact (overlap _ _ _).mpr ⟨h.2.1,h.1,h.2.2.symm⟩
    exact le_antisymm (aux u v) (aux v u)
  rw [Geometry.dist,Geometry.dist,he, Nat.add_comm]

theorem dist_refl (u : List α) : Geometry.dist u u = 0 := by
  have h := (overlap u u u.length).mpr ⟨le_rfl,le_rfl,rfl⟩
  unfold Geometry.dist
  omega

theorem edge_dist (h : edge u v) : Geometry.dist u v = 1 := by
  have aux : ∀ (x y : List α), child x y → Geometry.dist x y = 1 := by
    intro x y he
    obtain ⟨hl,ht⟩ := edge_test.mp he
    have hh := (overlap x y x.length).mpr ⟨le_rfl,by omega,by rw [List.take_length,ht]⟩
    have hb := bounds x y
    unfold Geometry.dist
    omega
  rcases h with h|h
  · exact aux _ _ h
  · rw [dist_comm]; exact aux _ _ h

theorem triangle (u v w : List α) :
    Geometry.dist u w ≤ Geometry.dist u v + Geometry.dist v w := by
  have h1 := common u w v
  have h2 := bounds u v
  have h3 := bounds w v
  rw [dist_comm v w]
  unfold Geometry.dist
  omega

omit [DecidableEq α] in
/-- Route from an ancestor x down to y, with its exact length.
P can be instantiated by existence of a walk of that length. -/
private theorem segment (C : Code f) (P : V → V → ℕ → Prop)
    (zero : ∀ x, P x x 0) (one : ∀ x y, edge (f x) (f y) → P x y 1)
    (join : ∀ x y z m n, P x y m → P y z n → P x z (m+n))
    (m : ℕ) (h : (f y).length = (f x).length + m)
    (eq : (f y).take (f x).length = f x) : P x y m := by
  induction m generalizing y with
  | zero =>
    have he := C.inj (show f y = f x by rwa [List.take_of_length_le (by omega)] at eq)
    subst y
    exact zero x
  | succ m ih =>
    obtain ⟨w,hw⟩ := parent C (x := y) (by intro e; rw [e,List.length_nil] at h; omega)
    obtain ⟨hl,ht⟩ := edge_test.mp hw
    have hp : (f w).take (f x).length = f x := by
      rw [← ht,List.take_take,min_eq_left (by omega),eq]
    exact join x w y m 1 (ih (by omega) hp) (one w y (Or.inl hw))

theorem path_length (C : Code f) (P : V → V → ℕ → Prop)
    (zero : ∀ x, P x x 0) (one : ∀ x y, edge (f x) (f y) → P x y 1)
    (rev : ∀ x y n, P x y n → P y x n)
    (join : ∀ x y z m n, P x y m → P y z n → P x z (m+n))
    (x y : V) : P x y (Geometry.dist (f x) (f y)) := by
  let k := shared (f x) (f y)
  have hh := (overlap (f x) (f y) k).mp le_rfl
  obtain ⟨w,hw⟩ := C.pref x k
  have hl : (f w).length = k := by rw [hw,List.length_take,min_eq_left hh.1]
  have hx := segment C P zero one join (x := w) (y := x) ((f x).length-k)
    (by omega) (by rw [hl,hw])
  have hy := segment C P zero one join (x := w) (y := y) ((f y).length-k)
    (by omega) (by rw [hl,hw,hh.2.2])
  have he : Geometry.dist (f x) (f y) = (f x).length-k + ((f y).length-k) := by
    change (f x).length + (f y).length - 2*k = _
    omega
  rw [he]
  exact join x w y _ _ (rev _ _ _ hx) hy

variable [Fintype V] [Fintype α]

instance decidableChild : DecidableRel (child (α := α)) := fun u v =>
  decidable_of_iff _ (edge_test (x := u) (y := v)).symm

instance decidableEdge : DecidableRel (edge (α := α)) := fun u v =>
  inferInstanceAs (Decidable (child u v ∨ child v u))

def words (f : V → List α) : Finset (List α) := Finset.univ.image f

def down (f : V → List α) (x : V) :=
  Finset.univ.filter (fun y => child (f x) (f y))

def up (f : V → List α) (x : V) :=
  Finset.univ.filter (fun y => child (f y) (f x))

def neighbors (f : V → List α) (x : V) :=
  Finset.univ.filter (fun y => edge (f x) (f y))

omit [Fintype α] in
theorem word_mem : u ∈ words f ↔ ∃ x, f x = u := by simp [words]

omit [Fintype α] in
theorem word_count (C : Code f) : (words f).card = Fintype.card V := by
  rw [words, Finset.card_image_of_injective _ C.inj, Finset.card_univ]

omit [Fintype α] in
theorem word_sum {M : Type} [AddCommMonoid M] (C : Code f) (g : List α → M) :
    (∑ v ∈ words f, g v) = ∑ x, g (f x) :=
  Finset.sum_image C.inj.injOn

omit [Fintype α] in
theorem up_count (C : Code f) (x : V) :
    (up f x).card = if f x = [] then 0 else 1 := by
  split
  · rename_i h
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    have he := longer (Finset.mem_filter.mp hy).2
    simp [h] at he
  · rename_i h
    obtain ⟨y,hy⟩ := parent C h
    refine Finset.card_eq_one.mpr ⟨y,?_⟩
    ext z
    simp only [up,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun hh => C.inj (unique_parent hh hy),fun he => he.symm ▸ hy⟩

theorem down_count (C : Code f) (x : V) :
    (down f x).card = (labels (words f) (f x)).card := by
  have h : (down f x).image f = leaves (f x) (labels (words f) (f x)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨k,label.mpr (word_mem.mpr ⟨y,hk⟩),hk.symm⟩
    · intro hw
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨y,hy⟩ := word_mem.mp (label.mp hk)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,hy⟩,hy⟩
  rw [← Finset.card_image_of_injective _ C.inj, h, leaves,
    Finset.card_image_of_injective _ (fun _ _ e => (List.append_singleton_inj.mp e).2)]

omit [Fintype α] in
theorem neighbor_count (f : V → List α) (x : V) :
    (neighbors f x).card = (down f x).card + (up f x).card := by
  classical
  have h : neighbors f x = down f x ∪ up f x := by
    ext y; simp [neighbors,down,up,edge]
  rw [h,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro y hd hu
  have h1 := longer (Finset.mem_filter.mp hd).2
  have h2 := longer (Finset.mem_filter.mp hu).2
  omega

theorem degree_count (C : Code f) (x : V) :
    (neighbors f x).card = degree (words f) (f x) := by
  rw [neighbor_count,down_count C,up_count C,degree]

omit [Fintype α] in
theorem degree_sum (C : Code f) :
    (∑ x, (neighbors f x).card) + 2 = 2 * Fintype.card V := by
  classical
  have hk : (∑ x, (down f x).card) = ∑ x, (up f x).card := by
    simp only [down,up, Finset.card_filter]
    rw [Finset.sum_comm]
  obtain ⟨r,hr⟩ := C.root
  have hp : ∑ v, (up f v).card + 1 = Fintype.card V := by
    have h0 : (up f r).card = 0 := by simp [up_count C,hr]
    have h1 : (∑ v ∈ Finset.univ.erase r, (up f v).card) =
        ∑ _v ∈ Finset.univ.erase r, (1 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hn : f v ≠ [] := fun he => (Finset.mem_erase.mp hv).1 (C.inj (he.trans hr.symm))
      rw [up_count C, if_neg hn]
    have hz := Finset.card_pos.mpr
      (show (Finset.univ : Finset V).Nonempty from ⟨r,Finset.mem_univ _⟩)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),h0,h1,
      Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]
    rw [Finset.card_univ] at hz
    omega
  simp only [neighbor_count,Finset.sum_add_distrib,hk]
  omega

end
end TreeExtrema.Codes

/-! ## 16. Encoding vertices by finite words -/

/-!
Label each step away from the root by the name of the new vertex.
Starting from any choice of a predecessor one unit closer to a fixed
root yields an injective, prefix-closed code on the same vertices.
-/
namespace TreeExtrema.Rooting
open Geometry Reduction Codes
noncomputable section

variable {V : Type}

def trace (p : V → V) : ℕ → V → List V
  | 0, _ => []
  | n+1, v => trace p n (p v) ++ [v]

def encode (p : V → V) (d : V → ℕ) (v : V) : List V := trace p (d v) v

theorem trace_length (p : V → V) (v : V) (n : ℕ) : (trace p n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [trace,ih]

structure Descent (root : V) (p : V → V) (d : V → ℕ) : Prop where
  at_zero : d root = 0
  step : ∀ v, v ≠ root → d v = d (p v) + 1

variable {p : V → V} {d : V → ℕ} {root v w : V}

theorem root_word (s : Descent root p d) : encode p d root = [] := by
  rw [encode,s.at_zero,trace]

theorem successor (s : Descent root p d) (h : v ≠ root) :
    encode p d v = encode p d (p v) ++ [v] := by
  rw [encode,s.step v h,trace,encode]

theorem unique_names (s : Descent root p d) : Function.Injective (encode p d) := by
  intro u v h
  by_cases hu : u = root
  · subst u
    rw [root_word s] at h
    by_cases hv : v = root
    · exact hv.symm
    · rw [successor s hv] at h
      simp at h
  by_cases hv : v = root
  · subst v
    rw [root_word s,successor s hu] at h
    simp at h
  rw [successor s hu,successor s hv] at h
  exact (List.append_singleton_inj.mp h).2

private theorem prefix_aux (s : Descent root p d)
    (n : ℕ) (v : V) (hv : d v ≤ n) (i : ℕ) :
    ∃ y, encode p d y = (encode p d v).take i := by
  by_cases hi : d v ≤ i
  · exact ⟨v, by rw [List.take_of_length_le (by simpa [encode,trace_length] using hi)]⟩
  have hn : v ≠ root := by intro h; subst v; have h0 := s.at_zero; omega
  have hs := s.step v hn
  cases n with
  | zero => omega
  | succ n =>
    rw [successor s hn,List.take_append_of_le_length (by rw [encode,trace_length];omega)]
    exact prefix_aux s n (p v) (by omega) i
termination_by n

theorem vertex_code (s : Descent root p d) : Code (encode p d) :=
  ⟨unique_names s,⟨root,root_word s⟩,fun x i => prefix_aux s (d x) x le_rfl i⟩

theorem parent_iff (s : Descent root p d) :
    child (encode p d w) (encode p d v) ↔ v ≠ root ∧ p v = w := by
  constructor
  · intro he
    have hn : v ≠ root := by
      intro h
      have hh := longer he
      rw [h,root_word s,List.length_nil] at hh
      omega
    exact ⟨hn,unique_names s (unique_parent ⟨v,successor s hn⟩ he)⟩
  · rintro ⟨hn,rfl⟩
    exact ⟨v,successor s hn⟩

/-- Choose a predecessor at each non-root vertex. All edges of the
resulting word tree lie in the input adjacency relation. -/
theorem spanning (root : V) (d : V → ℕ) (R : V → V → Prop)
    (hz : d root = 0) (hsym : ∀ x y, R x y → R y x)
    (step : ∀ v, v ≠ root → ∃ w, R w v ∧ d v = d w + 1) :
    ∃ f : V → List V, Code f ∧ f root = [] ∧ (∀ x, (f x).length = d x) ∧
      ∀ x y, edge (f x) (f y) → R x y := by
  have hp : ∀ v, ∃ w, v ≠ root → R w v ∧ d v = d w + 1 := by
    intro v
    by_cases h : v = root
    · exact ⟨v,fun hn => (hn h).elim⟩
    obtain ⟨w,hw⟩ := step v h
    exact ⟨w,fun _ => hw⟩
  let p : V → V := fun v => Classical.choose (hp v)
  have hw : ∀ v, v ≠ root → R (p v) v ∧ d v = d (p v) + 1 :=
    fun v => Classical.choose_spec (hp v)
  have s : Descent root p d := ⟨hz,fun v h => (hw v h).2⟩
  refine ⟨encode p d,vertex_code s,root_word s,fun x => trace_length p x (d x),?_⟩
  intro x y he
  rcases he with h|h
  · obtain ⟨hn,hh⟩ := (parent_iff s).mp h
    rw [← hh];exact (hw y hn).1
  · obtain ⟨hn,hh⟩ := (parent_iff s).mp h
    rw [← hh];exact hsym _ _ (hw x hn).1

variable {α : Type} [DecidableEq α] [Fintype V] {f : V → List α}

/-- If all word distances are bounded by the depth of one vertex,
its path from the empty word is a diameter. -/
theorem diameter_code (C : Code f) (t : V)
    (h : ∀ v w, Geometry.dist (f v) (f w) ≤ (f t).length) :
    Diametral (vertices (words f)) (f t) := by
  refine ⟨word_mem.mpr ⟨t,rfl⟩,?_,?_⟩
  · intro u hu i
    obtain ⟨x,rfl⟩ := word_mem.mp hu
    exact word_mem.mpr (C.pref x i)
  · intro u hu v hv
    obtain ⟨x,rfl⟩ := word_mem.mp hu
    obtain ⟨y,rfl⟩ := word_mem.mp hv
    exact h x y

/-- Relabel a finite word witness by 0,...,n−1. -/
theorem reindex {A : Finset (List α)} {r : List α} {n : ℕ}
    (T : Diametral (vertices A) r) (hs : A.card = n) :
    ∃ f : Fin n → List α, Code f ∧ words f = A := by
  let b := (Fintype.equivFinOfCardEq (α := ↥A) (by simpa using hs : Fintype.card ↥A = n)).symm
  let g := fun j => (b j).val
  have hm : ∀ u, u ∈ A ↔ ∃ j, g j = u := by
    intro u
    constructor
    · intro h
      obtain ⟨j,hj⟩ := b.surjective ⟨u,h⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    · rintro ⟨j,rfl⟩;exact (b j).property
  refine ⟨g,⟨fun i j he => b.injective (Subtype.ext he),
    (hm []).mp (by simpa using T.prefixes r T.last 0),?_⟩,?_⟩
  · intro v i
    exact (hm _).mp (T.prefixes _ (b v).property i)
  · ext u
    exact word_mem.trans (hm u).symm

end
end TreeExtrema.Rooting

/-! ## 17. Mathlib degrees, eccentricities and graph distances -/

/-!
The ordinary graph of a finite word code. Two words are adjacent when
one is obtained by appending a single letter to the other. Theorems here
use Mathlib's graph connectivity, walks, distances, and tree predicate.
-/
namespace TreeExtrema.Graph
open Geometry Reduction Codes Rooting
noncomputable section

variable {α V : Type} {f : V → List α} {x y : V}

def graph (f : V → List α) : SimpleGraph V where
  Adj u v := edge (f u) (f v)
  symm := fun _ _ h => Or.symm h
  loopless := ⟨fun x => irreflexive (f x)⟩

instance [DecidableEq α] : DecidableRel (graph f).Adj :=
  fun x y => decidableEdge (f x) (f y)

variable [DecidableEq α]

theorem walk_exists (C : Code f) (x y : V) :
    ∃ w : (graph f).Walk x y, w.length = Geometry.dist (f x) (f y) := by
  apply path_length C (fun x y k => ∃ w : (graph f).Walk x y, w.length = k)
  · exact fun _ => ⟨.nil,rfl⟩
  · exact fun _ _ h => ⟨.cons h .nil,rfl⟩
  · rintro _ _ _ ⟨w,hw⟩
    exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse,hw]⟩
  · rintro _ _ _ _ _ ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v.append w,by rw [SimpleGraph.Walk.length_append,hv,hw]⟩

theorem connected (C : Code f) : (graph f).Connected := by
  obtain ⟨s,_⟩ := C.root
  haveI : Nonempty V := ⟨s⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨w,_⟩ := walk_exists C x y
  exact ⟨w⟩

theorem walk_lower (w : (graph f).Walk x y) :
    Geometry.dist (f x) (f y) ≤ w.length := by
  induction w with
  | nil => rw [dist_refl,SimpleGraph.Walk.length_nil]
  | @cons x y z h w ih =>
    have ht := triangle (f x) (f y) (f z)
    have he := edge_dist (show edge (f x) (f y) from h)
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem distance (C : Code f) (x y : V) :
    (graph f).dist x y = Geometry.dist (f x) (f y) := by
  obtain ⟨w,hw⟩ := walk_exists C x y
  obtain ⟨p,hp⟩ := (connected C).exists_walk_length_eq_dist x y
  exact le_antisymm ((SimpleGraph.dist_le w).trans hw.le) ((walk_lower p).trans hp.le)

variable [Fintype V]

theorem neighbors_eq (f : V → List α) (v : V) :
    (graph f).neighborFinset v = neighbors f v := by
  rw [SimpleGraph.neighborFinset_eq_filter]
  rfl

theorem graph_tree (C : Code f) : (graph f).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected C,?_⟩
  have h := (graph f).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.degree,neighbors_eq] at h
  have htotal := degree_sum C
  have hc : (graph f).edgeFinset.card + 1 = Fintype.card V := by omega
  rw [SimpleGraph.edgeFinset_card] at hc
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact hc

theorem graph_degree [Fintype α] (C : Code f) (v : V) :
    (graph f).degree v = degree (words f) (f v) := by
  rw [SimpleGraph.degree,neighbors_eq,degree_count C]

theorem graph_maximum [Fintype α] (C : Code f) (Δ : ℕ) :
    (graph f).maxDegree = Δ ↔ ExactDegree (words f) Δ := by
  haveI : Nonempty V := (connected C).nonempty
  obtain ⟨v,hm⟩ := (graph f).exists_maximal_degree_vertex
  constructor
  · intro h
    refine ⟨?_,f v,word_mem.mpr ⟨v,rfl⟩,?_⟩
    · intro w hw
      obtain ⟨u,rfl⟩ := word_mem.mp hw
      rw [← graph_degree C,← h]
      exact (graph f).degree_le_maxDegree u
    · exact (graph_degree C v).symm.trans (hm.symm.trans h)
  · rintro ⟨hcap,w,hw,hdeg⟩
    obtain ⟨u,rfl⟩ := word_mem.mp hw
    apply le_antisymm
    · rw [hm,graph_degree C]
      exact hcap _ (word_mem.mpr ⟨_,rfl⟩)
    · rw [← hdeg,← graph_degree C]
      exact (graph f).degree_le_maxDegree _

theorem graph_eccent (C : Code f) {r : List α} (T : Diametral (vertices (words f)) r)
    (x : V) : ((graph f).eccent x).toNat = ecc r (f x) := by
  have he : IsEccentricity (vertices (words f)) (f x) (ecc r (f x)) :=
    eccentricity_eq T (word_mem.mpr ⟨x,rfl⟩)
  have hg : ∀ y, (graph f).edist x y = (Geometry.dist (f x) (f y) : ℕ) := by
    intro y
    rw [← ((connected C).preconnected x y).coe_dist_eq_edist,distance C]
  have heq : (graph f).eccent x = (ecc r (f x) : ℕ) := by
    apply le_antisymm
    · apply (SimpleGraph.eccent_le_iff _ _).mpr
      intro y
      rw [hg]
      exact_mod_cast he.2.1 _ (word_mem.mpr ⟨y,rfl⟩)
    · obtain ⟨u,hu,h⟩ := he.2.2
      obtain ⟨y,rfl⟩ := word_mem.mp hu
      rw [← h,← hg y]
      exact SimpleGraph.edist_le_eccent
  rw [heq];simp

/-- General degree–eccentricity index using Mathlib's degrees and
extended eccentricities. Connected finite graphs have finite values. -/
def score (a b : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ x, (G.degree x : ℝ)^a * ((G.eccent x).toNat : ℝ)^b

theorem score_eq [Fintype α] (C : Code f) {r : List α}
    (T : Diametral (vertices (words f)) r) (a b : ℝ) :
    score a b (graph f) = index a b (words f) r := by
  rw [score,index,word_sum C]
  apply Finset.sum_congr rfl
  intro x _
  rw [term,graph_degree C, graph_eccent C T]

end
end TreeExtrema.Graph

/-! ## 18. From arbitrary Mathlib trees to words and back -/

/-!
Translate arbitrary Mathlib trees into word trees by rooting at a
diameter endpoint. Connectedness supplies predecessors, and minimal
connectedness ensures that the word tree omits no edges.
-/
namespace TreeExtrema.Graph
open Geometry Reduction Codes Rooting
noncomputable section

variable {V : Type} {G : SimpleGraph V}

theorem predecessor (hc : G.Connected) (o v : V) (hne : v ≠ o) :
    ∃ w, G.Adj w v ∧ G.dist v o = G.dist w o + 1 := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v o
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h q =>
    have hu := SimpleGraph.dist_le q
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
    have ht : G.dist v o ≤ G.dist v w + G.dist w o := hc.dist_triangle
    rw [SimpleGraph.Walk.length_cons] at hp
    exact ⟨w,G.symm h,by omega⟩

variable [Fintype V]

theorem encode_tree (ht : G.IsTree) [DecidableEq V] :
    ∃ (f : V → List V) (t : V), Code f ∧ G = graph f ∧
      Diametral (vertices (words f)) (f t) := by
  haveI : Nonempty V := ht.connected.nonempty
  obtain ⟨⟨t,o⟩,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : V × V => G.dist p.1 p.2) Finset.univ_nonempty
  obtain ⟨f,C,_,hl,hsub⟩ := spanning o (fun u => G.dist u o) G.Adj
    SimpleGraph.dist_self (fun _ _ h => G.symm h) (predecessor ht.connected o)
  have hle : graph f ≤ G := fun x y h => hsub x y h
  have heq : G = graph f := le_antisymm
    ((SimpleGraph.isTree_iff_minimal_connected.mp ht).2 (connected C) hle) hle
  refine ⟨f,t,C,heq,diameter_code C t ?_⟩
  intro v w
  rw [← distance C,← heq, hl]
  exact hmax (v,w) (Finset.mem_univ _)

theorem translate {Δ : ℕ} [dG : DecidableRel G.Adj] (ht : G.IsTree) (hd : G.maxDegree = Δ)
    (a b : ℝ) [DecidableEq V] :
    ∃ (A : Finset (List V)) (r : List V),
      Diametral (vertices A) r ∧ A.card = Fintype.card V ∧
      ExactDegree A Δ ∧ score a b G = index a b A r := by
  obtain ⟨f,t,C,heq,hT⟩ := encode_tree ht
  subst G
  have hdG : dG = (fun x y => Codes.decidableEdge (f x) (f y)) := Subsingleton.elim _ _
  subst dG
  refine ⟨words f,f t,hT,word_count C,?_,?_⟩
  · exact (graph_maximum C Δ).mp hd
  · exact score_eq C hT a b

theorem realize_graph {n Δ : ℕ} {a b K : ℝ} (val : Bounds.Attains n Δ a b K) :
    ∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
      F.IsTree ∧ F.maxDegree = Δ ∧ score a b F = K := by
  obtain ⟨α,de,ft,A,r,ht,hn,hdeg,he⟩ := val
  obtain ⟨f,C,hf⟩ := reindex ht hn
  subst A
  exact ⟨graph f,inferInstance,graph_tree C,(graph_maximum C Δ).mpr hdeg,(score_eq C ht a b).trans he⟩

end
end TreeExtrema.Graph

/-! ## 19. The two sharp bounds for finite simple trees -/

/-!
Casselgren and Masre, Problem 3.1. Sharp lower and upper bounds on
the degree–eccentricity index of finite trees of prescribed order
and prescribed maximum degree, when a < 0 and b > 0.
-/
namespace TreeExtrema
open Graph
noncomputable section

/-- Both bounds with a finite numerical description and explicit
attainability in Mathlib's SimpleGraph. This includes paths and stars. -/
theorem problem31 {n Δ : ℕ} (hΔ : 2 ≤ Δ) (hn : Δ < n)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ (p : ProfilesDP.Plan) (D : ℕ),
      ProfilesDP.Eligible n (Δ-1) p ∧ Upper.feasible n (Δ-2) D ∧
      (∀ q, ProfilesDP.Eligible n (Δ-1) q →
        ProfilesDP.value a b (Δ-1) p ≤ ProfilesDP.value a b (Δ-1) q) ∧
      (∀ d, Upper.feasible n (Δ-2) d →
        Upper.value a b n (Δ-2) d ≤ Upper.value a b n (Δ-2) D) ∧
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTree → Fintype.card V = n → G.maxDegree = Δ →
        ProfilesDP.value a b (Δ-1) p ≤ score a b G ∧ score a b G ≤ Upper.value a b n (Δ-2) D) ∧
      (∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
        F.IsTree ∧ F.maxDegree = Δ ∧ score a b F = ProfilesDP.value a b (Δ-1) p) ∧
      (∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
        F.IsTree ∧ F.maxDegree = Δ ∧ score a b F = Upper.value a b n (Δ-2) D) := by
  classical
  obtain ⟨p,D,hp,hD,hmin,hmax,hbounds,hl,hu⟩ :=
    Bounds.both (c := Δ-2) (n := n) (by omega) ha hb
  have h1 : Δ-2+1 = Δ-1 := by omega
  have h2 : Δ-2+2 = Δ := by omega
  rw [h1] at hp hmin hbounds hl
  rw [h2] at hbounds hl hu
  refine ⟨p,D,hp,hD,hmin,hmax,?_,realize_graph hl,realize_graph hu⟩
  intro V _ G _ ht hsize hdeg
  obtain ⟨A,r,T,hA,hΔ',he⟩ := translate ht hdeg a b
  rw [he]
  exact hbounds V A r T (hA.trans hsize) hΔ'

/-- The remaining nontrivial order with maximum degree one. -/
theorem problem31_edge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.IsTree) (hd : G.maxDegree = 1) (a b : ℝ) :
    Fintype.card V = 2 ∧ score a b G = 2 := by
  classical
  obtain ⟨A,r,T,hA,hΔ,he⟩ := translate ht hd a b
  rw [← hA,he]
  exact Bounds.single_edge T hΔ a b

end
end TreeExtrema

/-! ## Dependency reports -/

#print axioms TreeExtrema.increment_lt_double
#print axioms TreeExtrema.endpoint_gain
#print axioms TreeExtrema.balance_transfer
#print axioms TreeExtrema.drop_quarter
#print axioms TreeExtrema.marginal_degree
#print axioms TreeExtrema.marginal_distance
#print axioms TreeExtrema.Geometry.eccentricity_eq
#print axioms TreeExtrema.Geometry.center_level_eq
#print axioms TreeExtrema.Geometry.leaf_branch_exists
#print axioms TreeExtrema.Geometry.move_bijection
#print axioms TreeExtrema.Geometry.moved_diameter
#print axioms TreeExtrema.Geometry.child_exchange
#print axioms TreeExtrema.Geometry.retained_nondecrease
#print axioms TreeExtrema.Geometry.branch_eccentricity
#print axioms TreeExtrema.Geometry.endpoint_eccentricities
#print axioms TreeExtrema.Allocation.merge_sites
#print axioms TreeExtrema.Allocation.packed_upper
#print axioms TreeExtrema.Allocation.packed_attained
#print axioms TreeExtrema.Allocation.balanced_lower
#print axioms TreeExtrema.Allocation.balanced_attained
#print axioms TreeExtrema.LeafEvaluation.rest_le
#print axioms TreeExtrema.LeafEvaluation.leaf_move_strict
#print axioms TreeExtrema.Reduction.label
#print axioms TreeExtrema.Reduction.same_order
#print axioms TreeExtrema.Reduction.same_degree_sums
#print axioms TreeExtrema.Reduction.same_degree_counts
#print axioms TreeExtrema.Reduction.transfer_strict
#print axioms TreeExtrema.Reduction.same_maximum
#print axioms TreeExtrema.Reduction.diameter_short
#print axioms TreeExtrema.Reduction.improve
#print axioms TreeExtrema.Reduction.maximizer_caterpillar
#print axioms TreeExtrema.Reduction.reduce_to_spine
#print axioms TreeExtrema.Spine.bounds
#print axioms TreeExtrema.Spine.overlap
#print axioms TreeExtrema.Spine.prefix_shared
#print axioms TreeExtrema.Spine.identify
#print axioms TreeExtrema.Spine.trunk
#print axioms TreeExtrema.Spine.depth_limits
#print axioms TreeExtrema.Spine.off_position
#print axioms TreeExtrema.Spine.project
#print axioms TreeExtrema.Spine.spine_not_satellite
#print axioms TreeExtrema.Spine.by_position
#print axioms TreeExtrema.Spine.count
#print axioms TreeExtrema.Spine.same_place
#print axioms TreeExtrema.Spine.spine_ecc
#print axioms TreeExtrema.Spine.edge_test
#print axioms TreeExtrema.Spine.caterpillar_depth
#print axioms TreeExtrema.Spine.spine_children
#print axioms TreeExtrema.Spine.trunk_degree
#print axioms TreeExtrema.Spine.two_ends
#print axioms TreeExtrema.Spine.satellite_ecc
#print axioms TreeExtrema.Spine.evaluate_fibre
#print axioms TreeExtrema.Spine.evaluate
#print axioms TreeExtrema.Spine.exact_iff
#print axioms TreeExtrema.Spine.positive_diameter
#print axioms TreeExtrema.Shape.common
#print axioms TreeExtrema.Shape.from_depths
#print axioms TreeExtrema.Shape.side_child
#print axioms TreeExtrema.Shape.shallow
#print axioms TreeExtrema.Shape.rod_length
#print axioms TreeExtrema.Shape.twig_length
#print axioms TreeExtrema.Shape.prefix_rod
#print axioms TreeExtrema.Shape.rod_position
#print axioms TreeExtrema.Shape.twig_position
#print axioms TreeExtrema.Shape.mem_build
#print axioms TreeExtrema.Shape.rod_mem
#print axioms TreeExtrema.Shape.built_diameter
#print axioms TreeExtrema.Shape.built_caterpillar
#print axioms TreeExtrema.Shape.built_load
#print axioms TreeExtrema.Shape.realize
#print axioms TreeExtrema.Upper.pos_mem
#print axioms TreeExtrema.Upper.pos_distinct
#print axioms TreeExtrema.Upper.positions_set
#print axioms TreeExtrema.Upper.radii_len
#print axioms TreeExtrema.Upper.descending
#print axioms TreeExtrema.Upper.packed_assignment
#print axioms TreeExtrema.Upper.attained
#print axioms TreeExtrema.Upper.candidate
#print axioms TreeExtrema.Upper.dominates
#print axioms TreeExtrema.Upper.best_diameter
#print axioms TreeExtrema.Upper.sharp_upper
#print axioms TreeExtrema.Rows.balance_le
#print axioms TreeExtrema.Rows.fill
#print axioms TreeExtrema.Rows.parts_sum
#print axioms TreeExtrema.Rows.minimize
#print axioms TreeExtrema.Rows.realize_row
#print axioms TreeExtrema.Levels.side_iff
#print axioms TreeExtrema.Levels.side_append
#print axioms TreeExtrema.Levels.arm_size
#print axioms TreeExtrema.Levels.arm_info
#print axioms TreeExtrema.Levels.spine_level
#print axioms TreeExtrema.Levels.arms_in
#print axioms TreeExtrema.Levels.radius_le
#print axioms TreeExtrema.Levels.ecc_le
#print axioms TreeExtrema.Levels.level_of
#print axioms TreeExtrema.Levels.side_parent
#print axioms TreeExtrema.Levels.center
#print axioms TreeExtrema.Levels.arm_support
#print axioms TreeExtrema.Levels.grow_iff
#print axioms TreeExtrema.Levels.grow_size
#print axioms TreeExtrema.Levels.off_iff
#print axioms TreeExtrema.Levels.next_layer
#print axioms TreeExtrema.Levels.next_size
#print axioms TreeExtrema.Levels.level_degree
#print axioms TreeExtrema.Levels.last_degree
#print axioms TreeExtrema.ProfilesDP.by_level
#print axioms TreeExtrema.ProfilesDP.count_levels
#print axioms TreeExtrema.ProfilesDP.no_more
#print axioms TreeExtrema.ProfilesDP.charge_eq
#print axioms TreeExtrema.ProfilesDP.evaluate_levels
#print axioms TreeExtrema.ProfilesDP.choose_axis
#print axioms TreeExtrema.ProfilesDP.extract
#print axioms TreeExtrema.ProfilesDP.read_back
#print axioms TreeExtrema.Assemble.valid_axis
#print axioms TreeExtrema.Assemble.option_count
#print axioms TreeExtrema.Assemble.option_side
#print axioms TreeExtrema.Assemble.select_rows
#print axioms TreeExtrema.Assemble.ready
#print axioms TreeExtrema.Assemble.mem_all
#print axioms TreeExtrema.Assemble.stage_exact
#print axioms TreeExtrema.Assemble.every_prefix
#print axioms TreeExtrema.Assemble.stage_prefix
#print axioms TreeExtrema.Assemble.entire_tree
#print axioms TreeExtrema.Assemble.reconstructed
#print axioms TreeExtrema.Assemble.matching
#print axioms TreeExtrema.Assemble.realize_profile
#print axioms TreeExtrema.Lower.bounded
#print axioms TreeExtrema.Lower.encodable
#print axioms TreeExtrema.Lower.finite_minimum
#print axioms TreeExtrema.Lower.has_plan
#print axioms TreeExtrema.Lower.sharp_lower
#print axioms TreeExtrema.Bounds.single_edge
#print axioms TreeExtrema.Bounds.both
#print axioms TreeExtrema.Codes.longer
#print axioms TreeExtrema.Codes.irreflexive
#print axioms TreeExtrema.Codes.unique_parent
#print axioms TreeExtrema.Codes.parent
#print axioms TreeExtrema.Codes.dist_comm
#print axioms TreeExtrema.Codes.dist_refl
#print axioms TreeExtrema.Codes.edge_dist
#print axioms TreeExtrema.Codes.triangle
#print axioms TreeExtrema.Codes.path_length
#print axioms TreeExtrema.Codes.word_mem
#print axioms TreeExtrema.Codes.word_count
#print axioms TreeExtrema.Codes.word_sum
#print axioms TreeExtrema.Codes.up_count
#print axioms TreeExtrema.Codes.down_count
#print axioms TreeExtrema.Codes.neighbor_count
#print axioms TreeExtrema.Codes.degree_count
#print axioms TreeExtrema.Codes.degree_sum
#print axioms TreeExtrema.Rooting.trace_length
#print axioms TreeExtrema.Rooting.root_word
#print axioms TreeExtrema.Rooting.successor
#print axioms TreeExtrema.Rooting.unique_names
#print axioms TreeExtrema.Rooting.vertex_code
#print axioms TreeExtrema.Rooting.parent_iff
#print axioms TreeExtrema.Rooting.spanning
#print axioms TreeExtrema.Rooting.diameter_code
#print axioms TreeExtrema.Rooting.reindex
#print axioms TreeExtrema.Graph.walk_exists
#print axioms TreeExtrema.Graph.connected
#print axioms TreeExtrema.Graph.walk_lower
#print axioms TreeExtrema.Graph.distance
#print axioms TreeExtrema.Graph.neighbors_eq
#print axioms TreeExtrema.Graph.graph_tree
#print axioms TreeExtrema.Graph.graph_degree
#print axioms TreeExtrema.Graph.graph_maximum
#print axioms TreeExtrema.Graph.graph_eccent
#print axioms TreeExtrema.Graph.score_eq
#print axioms TreeExtrema.Graph.predecessor
#print axioms TreeExtrema.Graph.encode_tree
#print axioms TreeExtrema.Graph.translate
#print axioms TreeExtrema.Graph.realize_graph
#print axioms TreeExtrema.problem31
#print axioms TreeExtrema.problem31_edge
