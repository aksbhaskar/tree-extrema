import Std

/-!
Distances from the endpoints and center of a longest path.

Root a tree at one endpoint. A vertex is encoded by the word of successive
edge labels on its path from the root, with siblings given distinct labels.
The vertices form a prefix-closed set. A word of length D in that set
specifies the opposite endpoint of a diameter when every distance is ≤ D.
This file uses only the Lean standard library.
-/

namespace TreeExtrema.Geometry

local notation "ℕ" => Nat

variable {α : Type} [DecidableEq α]

/-- Length of the longest common prefix. -/
def shared : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: xs, b :: ys => if a = b then shared xs ys + 1 else 0

/-- Go up to the common ancestor, then down to the other word. -/
def dist (x y : List α) : ℕ := x.length + y.length - 2 * shared x y

private theorem bounds (x y : List α) :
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
    have hb := bounds x r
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
    simp at hl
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

#print axioms TreeExtrema.Geometry.eccentricity_eq
#print axioms TreeExtrema.Geometry.center_level_eq
#print axioms TreeExtrema.Geometry.leaf_branch_exists
#print axioms TreeExtrema.Geometry.move_bijection
#print axioms TreeExtrema.Geometry.moved_diameter
#print axioms TreeExtrema.Geometry.child_exchange
#print axioms TreeExtrema.Geometry.retained_nondecrease
#print axioms TreeExtrema.Geometry.branch_eccentricity
#print axioms TreeExtrema.Geometry.endpoint_eccentricities
