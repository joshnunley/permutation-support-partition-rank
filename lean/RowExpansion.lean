import SwapEquation

/-! Expansion at one row, and the odd-size theorem. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}


omit [Fintype J] in
lemma length_of_sum {T : Type} [Fintype T] {m : ℕ} (hm : Fintype.card T = m)
    (b : T → Cut K I J) (h : ∀ x, f x = ∑ t, (b t).value x) : HasLength f m := by
  let p := Fintype.equivFinOfCardEq hm
  exact ⟨fun i => b (p.symm i), fun x => (h x).trans
    (Fintype.sum_equiv p _ _ (by intro i; simp))⟩

def rowSlice (f : Tensor K I J) (i : I) (j : J) (hn : 1 < Fintype.card I) : Cut K I J where
  side := {i}
  l := fun x => if x i = j then 1 else 0
  r := fun x => f (Function.update x i j)
  small := singleton_nonempty _
  large := by
    have e := card_rest ({i} : Finset I)
    rw [card_singleton] at e
    exact card_pos.mp (by omega)
  left := by
    intro x y h
    simp only [h i (mem_singleton_self _)]
  right := by
    intro x y h
    apply congrArg f
    funext k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      exact h k (by simp [hk])

lemma expansion (f : Tensor K I J) (hn : 1 < Fintype.card I) :
    HasLength f (Fintype.card J) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  apply length_of_sum rfl (fun j => rowSlice f i j hn)
  intro x
  simp [Cut.value, rowSlice, ite_mul]

theorem Full.odd (hf : Full f) (hn : 1 < Fintype.card I)
    (hj : Fintype.card J = Fintype.card I) (ho : Odd (Fintype.card I)) :
    Exact f (Fintype.card I) := by
  refine ⟨hj ▸ expansion f hn, ?_⟩
  rintro m ⟨b,hb⟩
  simpa only [Fintype.card_fin] using
    (hf.lower b hb hn rfl hj).resolve_right (fun h => (Nat.not_even_iff_odd.mpr ho) h.1)

def permanent (K I J : Type) [Field K] : Tensor K I J :=
  fun x => if Function.Bijective x then 1 else 0

omit [Fintype I] [Fintype J] in
lemma permanent_full : Full (permanent K I J) := by
  intro x
  simp [permanent]

omit [Fintype I] [Fintype J] in
@[simp] lemma permanent_eq (σ : I ≃ J) : permanent K I J σ = 1 := if_pos σ.bijective

lemma send_pair (hc : Fintype.card J = Fintype.card I) {i j : I} {b c : J}
    (hij : i ≠ j) (hbc : b ≠ c) :
    ∃ σ : I ≃ J, σ i = b ∧ σ j = c := by
  let e := Fintype.equivOfCardEq hc.symm
  let d := e.trans (Equiv.swap (e i) b)
  have he : d i = b := Equiv.swap_apply_left ..
  refine ⟨d.trans (Equiv.swap (d j) c),?_,Equiv.swap_apply_left ..⟩
  have hd : b ≠ d j := fun h => hij (d.injective (he.trans h))
  rw [Equiv.trans_apply, he, Equiv.swap_apply_of_ne_of_ne hd hbc]

lemma three {T : Type} [Fintype T] (hc : 2 < Fintype.card T) :
    ∃ a b c : T, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
  have he := card_rest ({a,b} : Finset T)
  rw [card_pair hb.symm] at he
  obtain ⟨c,hc⟩ := (card_pos (s := rest {a,b})).mp (by omega)
  simp only [mem_rest, mem_insert, mem_singleton, not_or] at hc
  exact ⟨a,b,c,hb.symm,Ne.symm hc.2,Ne.symm hc.1⟩

end MatchRank

#print axioms MatchRank.length_of_sum
#print axioms MatchRank.expansion
#print axioms MatchRank.Full.odd
#print axioms MatchRank.permanent_full
#print axioms MatchRank.permanent_eq
#print axioms MatchRank.send_pair
#print axioms MatchRank.three
