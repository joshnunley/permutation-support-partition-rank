import Chords
import Mathlib.Data.Fintype.Perm

/-! Double-count good assignments adjacent to a fixed assignment by a swap.
For a split of sizes s and t the good fraction is at most 2/(st+2). -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

def good (n : ℕ) [NeZero n] (S : Finset I) : Finset (I ≃ Mu n) :=
  univ.filter (Balanced S)

@[simp] lemma mem_good {S : Finset I} {e : I ≃ Mu n} :
    e ∈ good n S ↔ Balanced S e := by simp [good]

lemma sum_restores (n : ℕ) [NeZero n] (S : Finset I) :
    (∑ e : I ≃ Mu n, (restores S e).card) = S.card * (rest S).card * (good n S).card := by
  have he (p : I × I) : (∑ e : I ≃ Mu n, if Balanced S (exchange p e) then 1 else 0) =
      (good n S).card := by
    rw [Fintype.sum_equiv (exchange p) _ (fun e => if Balanced S e then 1 else 0) (fun _ => rfl)]
    simp [sum_boole, good]
  have h (e : I ≃ Mu n) : (restores S e).card =
      ∑ p ∈ S ×ˢ rest S, if Balanced S (exchange p e) then 1 else 0 := by
    simp [restores, sum_boole]
  simp_rw [h]
  rw [sum_comm]
  simp only [he, sum_const, card_product, smul_eq_mul]

lemma swaps (n : ℕ) [NeZero n] (S : Finset I) :
    (S.card * (rest S).card + 2) * (good n S).card ≤ 2 * Fintype.card (I ≃ Mu n) := by
  have he := sum_le_sum (s := univ) (fun (e : I ≃ Mu n) _ => restore_bound S e)
  rw [sum_restores, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul] at he
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (I ≃ Mu n))) (Balanced S)
  rw [card_univ] at hc
  rw [add_mul]
  unfold good at *
  omega

lemma total_zero (hn : 1 < n) (e : I ≃ Mu n) : ∑ i, root (e i) = 0 := by
  obtain ⟨a,ha⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Mu n) by rw [mu_card]; exact hn) 1
  have hh : root a ≠ 1 := fun h => ha (root_inj _ h)
  rw [Equiv.sum_comp e root]
  have he : root a * (∑ b : Mu n, root b) = ∑ b : Mu n, root b := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  exact (mul_eq_zero.mp (show (root a - 1) * (∑ b : Mu n, root b) = 0 by
    rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hh)

lemma balanced_rest {S : Finset I} {e : I ≃ Mu n} (hn : 1 < n) :
    Balanced (rest S) e ↔ Balanced S e := by
  have h := sum_add_sum_compl S (fun i => root (e i))
  rw [total_zero hn e] at h
  unfold Balanced rest
  constructor
  · intro he
    rwa [he, add_zero] at h
  · intro he
    rwa [he, zero_add] at h

omit [NeZero n] [Fintype I] in
lemma Balanced.size {S : Finset I} {e : I ≃ Mu n} (h : Balanced S e) (hs : S.Nonempty) :
    2 ≤ S.card := by
  by_contra hn
  have hc := card_pos.mpr hs
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  unfold Balanced at h
  rw [sum_singleton] at h
  exact root_ne _ h

end MatchRank

#print axioms MatchRank.mem_good
#print axioms MatchRank.sum_restores
#print axioms MatchRank.swaps
#print axioms MatchRank.total_zero
#print axioms MatchRank.balanced_rest
#print axioms MatchRank.Balanced.size
