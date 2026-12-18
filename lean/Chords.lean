import TensorCuts
import Mathlib.Tactic.LinearCombination

/-! At most two ordered pairs on the unit circle have a given nonzero difference. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

lemma chord (u v : Mu n) :
    starRingEnd ℂ (root u - root v) * (root u * root v) = root v - root u := by
  have h (a : Mu n) : starRingEnd ℂ (root a) * root a = 1 := by
    rw [Complex.conj_mul', show ‖root a‖ = 1 from Complex.norm_eq_one_of_mem_rootsOfUnity a.prop]
    simp
  rw [map_sub, sub_mul, ← mul_assoc, h, one_mul, mul_comm (root u), ← mul_assoc, h, one_mul]

lemma two_chords {u v a b : Mu n}
    (he : root u - root v = root a - root b) (hn : root u ≠ root v) :
    (u = a ∧ v = b) ∨ (root u = -root b ∧ root v = -root a) := by
  have hmul : root u * root v = root a * root b := by
    apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hn))
    rw [chord, he, chord]
    linear_combination -he
  have hprod : (root u - root a) * (root u + root b) = 0 := by
    linear_combination root u * he + hmul
  rcases mul_eq_zero.mp hprod with h | h
  · have h' := sub_eq_zero.mp h
    rw [h'] at he
    exact Or.inl ⟨root_inj _ h', root_inj _ (by linear_combination -he)⟩
  · exact Or.inr ⟨by linear_combination h, by linear_combination h - he⟩

def exchange (p : I × I) : Equiv.Perm (I ≃ Mu n) where
  toFun e := (Equiv.swap p.1 p.2).trans e
  invFun e := (Equiv.swap p.1 p.2).trans e
  left_inv e := by ext; simp
  right_inv e := by ext; simp

def valueSum (S : Finset I) (e : I ≃ Mu n) := ∑ i ∈ S, root (e i)

omit [NeZero n] in
lemma swap_sum {S : Finset I} (e : I ≃ Mu n) {p : I × I}
    (hp : p ∈ S ×ˢ rest S) (h : Balanced S (exchange p e)) :
    root (e p.1) - root (e p.2) = valueSum S e := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have he (i : I) (h : i ∈ S.erase p.1) : (exchange p e) i = e i := by
    have hne : i ≠ p.2 := fun eq => (mem_rest.mp hj) (eq ▸ (mem_erase.mp h).2)
    exact congrArg e (Equiv.swap_apply_of_ne_of_ne (mem_erase.mp h).1 hne)
  unfold Balanced at h
  rw [← add_sum_erase _ _ hi, sum_congr rfl (fun i h => congrArg root (he i h))] at h
  have hp' : exchange p e p.1 = e p.2 := congrArg e (Equiv.swap_apply_left ..)
  rw [hp'] at h
  unfold valueSum
  rw [← add_sum_erase _ _ hi]
  linear_combination -h

def restores (S : Finset I) (e : I ≃ Mu n) :=
  (S ×ˢ rest S).filter fun p => Balanced S (exchange p e)

lemma restore_bound (S : Finset I) (e : I ≃ Mu n) :
    (restores S e).card ≤ if Balanced S e then 0 else 2 := by
  have hd (p : I × I) (h : p ∈ restores S e) :
      root (e p.1) - root (e p.2) = valueSum S e :=
    swap_sum e (mem_filter.mp h).1 (mem_filter.mp h).2
  have hn (p : I × I) (h : p ∈ restores S e) : root (e p.1) ≠ root (e p.2) := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp h).1
    intro eq
    exact (mem_rest.mp hj) (e.injective (root_inj _ eq) ▸ hi)
  rcases (restores S e).eq_empty_or_nonempty with hem | ⟨p,hp⟩
  · simp [hem]
  have hbad : ¬ Balanced S e := fun h => hn _ hp (sub_eq_zero.mp ((hd _ hp).trans h))
  rw [if_neg hbad, ← card_erase_add_one hp]
  suffices he : ((restores S e).erase p).card ≤ 1 by omega
  have hq (q : I × I) (h : q ∈ (restores S e).erase p) :
      root (e q.1) = -root (e p.2) ∧ root (e q.2) = -root (e p.1) := by
    obtain ⟨hne,hr⟩ := mem_erase.mp h
    rcases two_chords ((hd _ hr).trans (hd _ hp).symm) (hn _ hr) with h' | h'
    · exact (hne (Prod.ext (e.injective h'.1) (e.injective h'.2))).elim
    · exact h'
  apply card_le_one.mpr
  intro a ha b hb
  exact Prod.ext (e.injective (root_inj _ ((hq a ha).1.trans (hq b hb).1.symm)))
    (e.injective (root_inj _ ((hq a ha).2.trans (hq b hb).2.symm)))

end MatchRank

#print axioms MatchRank.chord
#print axioms MatchRank.two_chords
#print axioms MatchRank.swap_sum
#print axioms MatchRank.restore_bound
