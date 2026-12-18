import MatrixDegrees

/-! Any perfect matching can be made the leading term while preserving
the column filtration. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

abbrev Key (I J : Type) := Lex (J → ℤ) ×ₗ ℕ ×ₗ Lex (Ex (I × J))

def priority (σ : I ≃ J) : Ex (I × J) →+ Key I J where
  toFun x := toLex (toLex ((cols I J).wt x), toLex (∑ i, x (i, σ i), toLex x))
  map_zero' := by
    change toLex (_, toLex (_, toLex (0 : Ex (I × J)))) = _
    simp
  map_add' x y := by
    simp only [map_add, Pi.add_apply, sum_add_distrib]
    rfl

lemma priority_inj (σ : I ≃ J) : Function.Injective (priority σ) :=
  fun _ _ e => congrArg (fun k : Key I J => ofLex (ofLex (ofLex k).2).2) e

section
variable [LinearOrder J] [LinearOrder (I × J)]

lemma priority_refines (σ : I ≃ J) (x y : Ex (I × J)) (h : priority σ x ≤ priority σ y) :
    toLex ((cols I J).wt x) ≤ toLex ((cols I J).wt y) := Prod.Lex.monotone_fst _ _ h

lemma priority_le (σ τ : I ≃ J) : priority σ (graph τ) ≤ priority σ (graph σ) := by
  by_cases h : τ = σ
  · exact h ▸ le_rfl
  have hne : ∃ i, τ i ≠ σ i := by
    by_contra! h'
    exact h (Equiv.ext h')
  have hd : (∑ i, graph τ (i, σ i)) < ∑ i, graph σ (i, σ i) := by
    apply sum_lt_sum
    · intro i _
      by_cases e : τ i = σ i <;> simp [graph, e]
    · obtain ⟨i, hi⟩ := hne
      exact ⟨i,mem_univ _,by simp [graph, hi]⟩
  apply Prod.Lex.le_iff.mpr
  refine Or.inr ⟨?_,Prod.Lex.le_iff.mpr (Or.inl hd)⟩
  change toLex ((cols I J).wt (graph τ)) = toLex ((cols I J).wt (graph σ))
  rw [cols_graph, cols_graph]

lemma Matching.leads {f : Poly K (I × J)} (hf : Matching f) (σ : I ≃ J) :
    Leads (priority σ) f (graph σ) := by
  refine ⟨(hf _).mpr ⟨σ,rfl⟩, ?_⟩
  intro x hx
  obtain ⟨τ,rfl⟩ := (hf _).mp hx
  exact priority_le σ τ

end

theorem Matching.obstruction {f : Poly K (I × J)} (hf : Matching f)
    (w : I → ℂ) (v : J → ℂ) (Z : Finset ℂ) (hne : Z.Nonempty)
    (hz : ∀ z ∈ Z, ∃ σ : I ≃ J, ∀ i, w i = z * v (σ i)) :
    Obstruction (rows I J) f 1 (weighted w) Z.card := by
  let ordJ : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective
  let ordV : LinearOrder (I × J) := LinearOrder.lift' _ (Fintype.equivFin (I × J)).injective
  apply from_leaders (L := Key I J) (c := cols I J)
    (r := toLex) toLex.injective _ _ _ (weighted v) _ hne
  intro z h
  obtain ⟨σ,hσ⟩ := hz z h
  exact ⟨priority σ, priority_inj σ, priority_refines σ, graph σ, hf.leads σ,
    erase_graph w v z σ hσ⟩

end MatchRank

#print axioms MatchRank.priority_inj
#print axioms MatchRank.priority_refines
#print axioms MatchRank.priority_le
#print axioms MatchRank.Matching.leads
#print axioms MatchRank.Matching.obstruction
