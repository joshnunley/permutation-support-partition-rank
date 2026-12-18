import IdealPairs

/-! A two-term Hilbert-function recurrence. This also works for zero divisors. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}


section
variable {A : Type} [AddCommGroup A] [Module K A]

lemma dim_map (M : Submodule K A) [FiniteDimensional K M] (f : A →ₗ[K] A) :
    finrank K (M.map f) + finrank K (M ⊓ LinearMap.ker f : Submodule K A) = finrank K M := by
  have h := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.comapSubtypeEquivOfLe
    (show M ⊓ LinearMap.ker f ≤ M from inf_le_left)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at e
  rwa [e] at h

lemma dim_step (M N : Submodule K A) [FiniteDimensional K M] [FiniteDimensional K N]
    (f : A →ₗ[K] A) :
    finrank K (N ⊔ M.map f : Submodule K A) +
      finrank K (M ⊓ N.comap f : Submodule K A) = finrank K N + finrank K M := by
  have : FiniteDimensional K (M ⊓ N.comap f : Submodule K A) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional K (M.map f) := by
    rw [← LinearMap.range_domRestrict]
    infer_instance
  have h := Submodule.finrank_sup_add_finrank_inf_eq (M.map f) N
  rw [sup_comm, Submodule.map_inf_eq_map_inf_comap] at h
  have k : LinearMap.ker f ≤ N.comap f := by
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact N.zero_mem
  have e := dim_map (M ⊓ N.comap f) f
  rw [inf_assoc, inf_eq_right.mpr k] at e
  have d := dim_map M f
  omega

end

namespace Piece
lemma step (P : Piece g K) {s : D} {q : Poly K V} (hq : g.Homog s q) (d : D) :
    P.H d - P.H (d - s) = (P.plus hq).H d - (P.colon hq).H (d - s) := by
  have he : (P.colon hq).J.dim (d - s) =
      (finrank K (P.J.part (d - s) ⊓ (P.I.part d).comap (LinearMap.mulLeft K q) :
        Submodule K (Poly K V)) : ℂ) :=
    congrArg (fun t => (finrank K (P.J.part (d - s) ⊓ (P.I.part t).comap
      (LinearMap.mulLeft K q) : Submodule K (Poly K V)) : ℂ)) (add_sub_cancel s d)
  simp only [H, he]
  simp only [Sheet.dim, plus, colon]
  have h := congrArg (fun n : ℕ => (n : ℂ))
    (dim_step (P.J.part (d - s)) (P.I.part d) (LinearMap.mulLeft K q))
  simp only [Nat.cast_add] at h
  have aux (a b c d e f : ℂ) (h : e + f = b + c) :
      a - b - (c - d) = a - e - (f - d) := by
    calc
      _ = a + d - (b + c) := by abel
      _ = a - e - (f - d) := by rw [← h]; abel
  exact aux _ _ _ _ _ _ h

end Piece
end MatchRank

#print axioms MatchRank.dim_map
#print axioms MatchRank.dim_step
#print axioms MatchRank.Piece.step
