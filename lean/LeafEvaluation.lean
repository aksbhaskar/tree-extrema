import SpineGeometry
import TreeExtrema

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

#print axioms TreeExtrema.LeafEvaluation.rest_le
#print axioms TreeExtrema.LeafEvaluation.leaf_move_strict
