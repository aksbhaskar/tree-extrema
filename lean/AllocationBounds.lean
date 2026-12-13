import TreeExtrema

/-!
Finite allocation bounds for the degree–eccentricity index.

The first theorem compares all bounded lists of leaf counts on an ordered
spine. The second compares arbitrary child counts with the balanced ones.
The hypotheses are numerical. The construction of a tree from the lists
and the reduction from an arbitrary tree remain separate graph arguments.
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

#print axioms TreeExtrema.Allocation.merge_sites
#print axioms TreeExtrema.Allocation.packed_upper
#print axioms TreeExtrema.Allocation.packed_attained
#print axioms TreeExtrema.Allocation.balanced_lower
#print axioms TreeExtrema.Allocation.balanced_attained
