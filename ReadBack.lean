import FiniteBounds

open TreeExtrema
#print TreeExtrema.Graph.score
#print TreeExtrema.ProfilesDP.value
#print TreeExtrema.Upper.value
#print TreeExtrema.Upper.feasible
#print TreeExtrema.Rows.admissible
#print TreeExtrema.Rows.cost
#print TreeExtrema.ProfilesDP.Eligible
#check @TreeExtrema.problem31
#print axioms TreeExtrema.problem31
#print axioms TreeExtrema.problem31_edge

/- Check the exported theorem against a restatement using ordinary Mathlib
graph operations. This statement deliberately avoids the project's score,
word-tree, rooting, and maximum-degree definitions. -/
theorem restated {n Δ : ℕ} (hΔ : 2 ≤ Δ) (hn : Δ < n)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∃ (p : ProfilesDP.Plan) (D : ℕ),
      ProfilesDP.Eligible n (Δ-1) p ∧ Upper.feasible n (Δ-2) D ∧
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsTree → Fintype.card V = n → G.maxDegree = Δ →
        ProfilesDP.value a b (Δ-1) p ≤
          ∑ v, (G.degree v : ℝ)^a * ((G.eccent v).toNat : ℝ)^b ∧
        (∑ v, (G.degree v : ℝ)^a * ((G.eccent v).toNat : ℝ)^b) ≤
          Upper.value a b n (Δ-2) D) ∧
      (∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
        F.IsTree ∧ F.maxDegree = Δ ∧
        (∑ v, (F.degree v : ℝ)^a * ((F.eccent v).toNat : ℝ)^b)
          = ProfilesDP.value a b (Δ-1) p) ∧
      (∃ (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
        F.IsTree ∧ F.maxDegree = Δ ∧
        (∑ v, (F.degree v : ℝ)^a * ((F.eccent v).toNat : ℝ)^b)
          = Upper.value a b n (Δ-2) D) := by
  obtain ⟨p,D,hp,hD,_,_,ht,hl,hu⟩ := problem31 hΔ hn ha hb
  exact ⟨p,D,hp,hD,ht,hl,hu⟩

#print axioms restated
