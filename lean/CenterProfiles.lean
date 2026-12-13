import SpineGeometry

/-!
Two ingredients in realizing the profiles for the lower bound.
First, arbitrary child counts with two positive entries can be assigned
while reserving the first two children for two chosen parents. The second
part computes eccentricity in the two possible centered word models.
-/

namespace TreeExtrema.Profiles

/-- Entry j records the parent index of child j. -/
def blocks : List Nat → List Nat
  | [] => []
  | k :: ks => List.replicate k 0 ++ (blocks ks).map Nat.succ

def Fits (counts parents : List Nat) : Prop :=
  parents.length = counts.sum ∧ ∀ i, parents.count i = counts[i]?.getD 0

private theorem length_blocks (ks : List Nat) : (blocks ks).length = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [blocks, ih]

private theorem count_successors (xs : List Nat) (i : Nat) :
    (xs.map Nat.succ).count (i + 1) = xs.count i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = i
    · subst x; simp
    · simp [h]

private theorem count_blocks (ks : List Nat) (i : Nat) :
    (blocks ks).count i = ks[i]?.getD 0 := by
  induction ks generalizing i with
  | nil => cases i <;> rfl
  | cons k ks ih =>
    rw [blocks, List.count_append]
    cases i with
    | zero =>
      have h : 0 ∉ (blocks ks).map Nat.succ := by simp
      rw [List.count_replicate_self, List.count_eq_zero_of_not_mem h]
      simp
    | succ i =>
      rw [count_successors, ih]
      simp [List.count_replicate]

/-- An assignment satisfying the count equation never uses a missing parent. -/
theorem parent_in_range {ks ps : List Nat} (h : Fits ks ps)
    {i : Nat} (hi : i ∈ ps) : i < ks.length := by
  apply Classical.byContradiction
  intro hbad
  have hzero := h.2 i
  rw [List.getElem?_eq_none (by omega)] at hzero
  have hp : 0 < ps.count i := List.count_pos_iff.mpr hi
  simp at hzero
  omega

/-- A single center supplies both first edges of an even diameter. -/
theorem single_root (s : Nat) : Fits [s+2] (0 :: 0 :: List.replicate s 0) := by
  have h : Fits [s+2] (blocks [s+2]) := ⟨length_blocks _, count_blocks _⟩
  simpa [blocks, List.replicate_succ] using h

/-- Reserve one child for each of the first two parents and then fill the
residual counts. The number of children and every individual count agree. -/
theorem two_arms (p q : Nat) (ks : List Nat) :
    Fits ((p+1) :: (q+1) :: ks) (0 :: 1 :: blocks (p :: q :: ks)) := by
  constructor
  · simp only [List.length_cons, length_blocks, List.sum_cons]; omega
  · intro i
    cases i with
    | zero => simp [count_blocks]
    | succ i =>
      cases i with
      | zero => simp [count_blocks]
      | succ i => simp [count_blocks]

/-- Larger parts first, so the paths can always use indices 0 and 1. -/
def splitCounts (m q r : Nat) :=
  List.replicate r (q+1) ++ List.replicate (m-r) q

private theorem copies_sum (n k : Nat) : (List.replicate n k).sum = n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- The balanced row has the required width and total. Every individual
count lies under the prescribed cap H, including when the row is full. -/
theorem split_feasible (m q r H : Nat) (hr : r < m) (hc : m*q+r ≤ m*H) :
    (splitCounts m q r).length = m ∧ (splitCounts m q r).sum = m*q+r ∧
    ∀ v ∈ splitCounts m q r, v ≤ H := by
  unfold splitCounts
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, List.length_replicate]
    omega
  · rw [List.sum_append, copies_sum, copies_sum, Nat.mul_succ,
        Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨hne, heq⟩ := List.mem_replicate.mp h
      have hlt : q < H := Nat.lt_of_mul_lt_mul_left (show m*q < m*H by omega)
      omega
    · have heq := (List.mem_replicate.mp h).2
      have hle : q ≤ H := Nat.le_of_mul_le_mul_left (show m*q ≤ m*H by omega) (by omega)
      omega

/-- One designated parent takes H children. The other m parents have enough
room for the remainder. The cap is therefore attained as well as respected. -/
theorem marked_feasible (m q r H : Nat) (hr : r < m) (hc : H + (m*q+r) ≤ (m+1)*H) :
    (H :: splitCounts m q r).length = m+1 ∧
    (H :: splitCounts m q r).sum = H + (m*q+r) ∧
    H ∈ H :: splitCounts m q r ∧ ∀ v ∈ H :: splitCounts m q r, v ≤ H := by
  rw [Nat.succ_mul] at hc
  obtain ⟨hlen, hsum, hcap⟩ := split_feasible m q r H hr (by omega)
  refine ⟨by rw [List.length_cons, hlen], by rw [List.sum_cons, hsum], by simp, ?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with he | hs
  · omega
  · exact hcap _ hs

private theorem split_positive (m q r : Nat) (hm : 1 ≤ m) (hs : 1 ≤ m*q+r) :
    ∃ p ks, splitCounts m q r = (p+1) :: ks := by
  cases r with
  | zero =>
    cases q with
    | zero => simp at hs
    | succ q =>
      cases m with
      | zero => omega
      | succ m => exact ⟨q, List.replicate m (q+1), by simp [splitCounts, List.replicate_succ]⟩
  | succ r =>
    exact ⟨q, List.replicate r (q+1) ++ List.replicate (m-(r+1)) q,
      by simp [splitCounts, List.replicate_succ]⟩

/-- Every unmarked balanced level continues both arms when its width and
the number of children are each at least two. -/
theorem unmarked_links (m q r : Nat) (hm : 2 ≤ m) (hs : 2 ≤ m*q+r) :
    ∃ ps, Fits (splitCounts m q r) (0 :: 1 :: ps) := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m =>
      cases r with
      | zero =>
        cases q with
        | zero => simp at hs
        | succ q =>
          have h := two_arms q q (List.replicate m (q+1))
          exact ⟨_, by simpa [splitCounts, List.replicate_succ] using h⟩
      | succ r =>
        cases r with
        | zero =>
          cases q with
          | zero => simp at hs
          | succ q =>
            have h := two_arms (q+1) q (List.replicate m (q+1))
            exact ⟨_, by simpa [splitCounts, List.replicate_succ] using h⟩
        | succ r =>
          have h := two_arms q q (List.replicate r (q+1) ++ List.replicate (m-r) q)
          exact ⟨_, by simpa [splitCounts, List.replicate_succ] using h⟩

/-- The designated vertex has H children. One remaining child suffices
for the other arm even if all but one of the free counts vanish. -/
theorem marked_links (H m q r : Nat) (hh : 1 ≤ H) (hm : 1 ≤ m)
    (hs : 1 ≤ m*q+r) : ∃ ps, Fits (H :: splitCounts m q r) (0 :: 1 :: ps) := by
  obtain ⟨p, ks, he⟩ := split_positive m q r hm hs
  rw [he]
  cases H with
  | zero => omega
  | succ H => exact ⟨_, two_arms H p ks⟩

open TreeExtrema.Geometry

variable {α : Type} [DecidableEq α]

/-- For a single center, two arms of length h with different first
edges give an exact eccentricity for every word, even off those arms. -/
theorem even_center {V : List α → Prop} (h : Nat)
    (hmax : ∀ y, V y → y.length ≤ h)
    {a b : α} {u v : List α} (hne : a ≠ b)
    (hu : V (a :: u)) (hv : V (b :: v))
    (lu : (a :: u).length = h) (lv : (b :: v).length = h)
    {x : List α} (hx : V x) : IsEccentricity V x (h + x.length) := by
  refine ⟨hx, ?_, ?_⟩
  · intro y hy
    have hb := hmax y hy
    unfold dist
    omega
  · have hd : shared x (a :: u) = 0 ∨ shared x (b :: v) = 0 := by
      cases x with
      | nil => exact Or.inl rfl
      | cons c xs =>
        by_cases hc : c = a
        · subst c; exact Or.inr (by simp [shared, hne])
        · exact Or.inl (by simp [shared, hc])
    rcases hd with h1 | h2
    · exact ⟨_, hu, by unfold dist; rw [h1, lu]; omega⟩
    · exact ⟨_, hv, by unfold dist; rw [h2, lv]; omega⟩

/-- With a central edge each word belongs to one of its two sides. -/
def edgeDist (x y : Bool × List α) : Nat :=
  if x.1 = y.1 then dist x.2 y.2 else x.2.length + 1 + y.2.length

theorem odd_center {V : Bool × List α → Prop} (h : Nat)
    (hmax : ∀ y, V y → y.2.length ≤ h)
    (harms : ∀ side, ∃ w, V (side,w) ∧ w.length = h)
    (x : Bool × List α) :
    (∀ y, V y → edgeDist x y ≤ h + 1 + x.2.length) ∧
    ∃ y, V y ∧ edgeDist x y = h + 1 + x.2.length := by
  constructor
  · intro y hy
    have hb := hmax y hy
    unfold edgeDist dist
    split <;> omega
  · obtain ⟨w, hw, hl⟩ := harms (!x.1)
    refine ⟨_, hw, ?_⟩
    have hn : x.1 ≠ !x.1 := by cases x.1 <;> decide
    simp only [edgeDist, if_neg hn]
    omega

end TreeExtrema.Profiles

#print axioms TreeExtrema.Profiles.parent_in_range
#print axioms TreeExtrema.Profiles.single_root
#print axioms TreeExtrema.Profiles.two_arms
#print axioms TreeExtrema.Profiles.split_feasible
#print axioms TreeExtrema.Profiles.marked_feasible
#print axioms TreeExtrema.Profiles.unmarked_links
#print axioms TreeExtrema.Profiles.marked_links
#print axioms TreeExtrema.Profiles.even_center
#print axioms TreeExtrema.Profiles.odd_center
