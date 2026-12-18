import ScaledUpper

/-! The two possible ranks, with an exact test for the lower one. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

omit [Fintype J] in
lemma Exact.unique {m n : ℕ} (h : Exact f m) (k : Exact f n) : m = n :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)

/-- The rank can drop below the row expansion exactly for even sizes at least
four and only by entrywise rescalings of the determinant. The rescalings
are over the original field. -/
theorem Full.saving_iff (hf : Full f) (e : I ≃ J) (hn : 1 < Fintype.card I) :
    (∃ m < Fintype.card I, HasLength f m) ↔
      3 < Fintype.card I ∧ Even (Fintype.card I) ∧ ScaledDet e f := by
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨hbig,hev,_⟩ := hf.short hn (Fintype.card_congr e).symm hm h
    exact ⟨hbig,hev,hf.rigid hn e hm h⟩
  · rintro ⟨hbig,hev,h⟩
    exact ⟨Fintype.card I - 1,by omega,h.upper (by omega) hev⟩

theorem classification (hf : Full f) (e : I ≃ J) (hn : 1 < Fintype.card I) :
    Exact f (if 3 < Fintype.card I ∧ Even (Fintype.card I) ∧ ScaledDet e f
      then Fintype.card I - 1 else Fintype.card I) := by
  have hj := (Fintype.card_congr e).symm
  split
  · rename_i h
    refine ⟨h.2.2.upper (by omega) h.2.1, ?_⟩
    intro m hm
    rcases lt_or_ge m (Fintype.card I) with h'|h'
    · exact (hf.short hn hj h' hm).2.2.1.ge
    · omega
  · rename_i h
    refine ⟨hj ▸ expansion f hn, ?_⟩
    intro m hm
    exact le_of_not_gt fun he => h ((hf.saving_iff e hn).mp ⟨_,he,hm⟩)

theorem determinant_all (K : Type) [Field K] (e : I ≃ J) (hn : 1 < Fintype.card I) :
    Exact (detTable K e) (if 3 < Fintype.card I ∧ Even (Fintype.card I)
      then Fintype.card I - 1 else Fintype.card I) := by
  have hs : ScaledDet e (detTable K e) := ⟨fun _ _ => 1, fun _ _ => one_ne_zero, by simp⟩
  simpa only [hs, and_true] using classification (det_full (K := K) e) e hn

theorem perm_eq_det (h₂ : (2 : K) = 0) (e : I ≃ J) :
    permanent K I J = detTable K e := by
  have he (σ : I ≃ J) : sgn K e σ = 1 := by
    have h : (-1 : K) = 1 := by linear_combination -h₂
    unfold sgn
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.trans e.symm)) with hh|hh <;> simp [hh,h]
  funext x
  by_cases h : Function.Bijective x
  · rw [permanent, if_pos h, detTable, dif_pos h, he]
  · rw [permanent, if_neg h, detTable, dif_neg h]

theorem permanent_all (K : Type) [Field K] (hn : 1 < Fintype.card I)
    (hj : Fintype.card J = Fintype.card I) :
    Exact (permanent K I J)
      (if 3 < Fintype.card I ∧ Even (Fintype.card I) ∧ (2 : K) = 0
       then Fintype.card I - 1 else Fintype.card I) := by
  by_cases h : (2 : K) = 0
  · let e := Fintype.equivOfCardEq hj.symm
    rw [perm_eq_det h e]
    simpa only [h, and_true] using determinant_all K e hn
  · simpa [h] using permanent_exact h hn hj


end MatchRank

#print axioms MatchRank.Exact.unique
#print axioms MatchRank.Full.saving_iff
#print axioms MatchRank.classification
#print axioms MatchRank.determinant_all
#print axioms MatchRank.perm_eq_det
#print axioms MatchRank.permanent_all
