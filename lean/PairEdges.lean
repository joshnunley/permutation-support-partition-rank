import Tight

/-! Two disjoint pairs can be balanced simultaneously. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

omit [NeZero n] [Fintype I] in
lemma opposite (hn : Even n) (x : Mu n) : ∃ y : Mu n, root y = -root x := by
  have h : (-x.val) ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity, hn.neg_pow]
    exact (mem_rootsOfUnity ..).mp x.prop
  exact ⟨⟨_,h⟩, rfl⟩

omit [NeZero n] [Fintype I] in
lemma together (hn : Even n) (S T : Finset I) (hs : S.card = 2) (ht : T.card = 2)
    (hd : Disjoint S T) (e : I ≃ Mu n) (he : Balanced S e) :
    ∃ e' : I ≃ Mu n, Balanced S e' ∧ Balanced T e' := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ht
  have hu : u ∉ S := fun h => disjoint_left.mp hd h (by simp)
  have hv : v ∉ S := fun h => disjoint_left.mp hd h (by simp)
  obtain ⟨a,ha⟩ := opposite hn (e u)
  let w := e.symm a
  have hw : root (e w) = -root (e u) := by simpa [w] using ha
  have hwu : w ≠ u := by
    intro h
    rw [h] at hw
    exact root_ne _ (by linear_combination hw / 2)
  have hw' : w ∉ S := by
    intro h
    have heq : (S.erase w).card = 1 := by have := card_erase_add_one h; omega
    obtain ⟨b,hb⟩ := card_eq_one.mp heq
    unfold Balanced at he
    rw [← add_sum_erase _ _ h, hb, sum_singleton, hw] at he
    have hbu : b = u := e.injective (root_inj _ (by linear_combination he))
    exact hu (mem_of_mem_erase (show u ∈ S.erase w by simp [hb, hbu]))
  refine ⟨exchange (v,w) e, ?_, ?_⟩
  · unfold Balanced
    refine Eq.trans (sum_congr rfl (fun i hi => ?_)) he
    have hiv : i ≠ v := fun e => hv (e ▸ hi)
    have hiw : i ≠ w := fun e => hw' (e ▸ hi)
    exact congrArg (fun x => root (e x)) (Equiv.swap_apply_of_ne_of_ne hiv hiw)
  · have e₁ : exchange (v,w) e u = e u :=
      congrArg e (Equiv.swap_apply_of_ne_of_ne huv hwu.symm)
    have e₂ : exchange (v,w) e v = e w := congrArg e (Equiv.swap_apply_left ..)
    simp [Balanced, huv, e₁, e₂, hw]

namespace Tight
variable {T : Type} [Fintype T] {E : T → Finset I} (h : Tight n E)
include h

omit [NeZero n] [Fintype I] in
lemma meet (hn : 1 < n) (i j : T) : ∃ x ∈ E i, x ∈ E j := by
  by_contra! hd
  have he : Disjoint (E i) (E j) := disjoint_left.mpr (fun _ hi hj => hd _ hi hj)
  obtain ⟨e, hi⟩ := h.hit i
  obtain ⟨e',h₁,h₂⟩ := together (h.even hn) _ _ (h.pair i) (h.pair j) he e hi
  have hij := h.unique i j e' h₁ h₂
  subst j
  have hne : (E i).Nonempty := card_pos.mp (by rw [h.pair]; decide)
  exact hne.ne_empty (disjoint_self.mp he)

omit [NeZero n] [Fintype I] in
lemma injective : Function.Injective E := by
  intro i j he
  obtain ⟨e,hi⟩ := h.hit i
  exact h.unique i j e hi (he ▸ hi)

end Tight
end MatchRank

#print axioms MatchRank.opposite
#print axioms MatchRank.together
#print axioms MatchRank.Tight.meet
#print axioms MatchRank.Tight.injective
