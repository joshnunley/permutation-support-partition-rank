import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Regular
import Mathlib.Tactic.Ring

/-!
A replacement identity over any integral domain.

Suppose F is a sum of one distinguished one-variable factor per position,
multiplied by functions of the other positions. If two copies of c force
zero, F is determined by its values with one copy of c.
-/
noncomputable section
open scoped Classical
open Finset Function
namespace MatchRank
variable {A I J T : Type} [CommRing A] [IsDomain A]
  (ρ : T → I) (L : T → J → A) (c : J)

lemma eliminate (hρ : Injective ρ) (hL : ∀ i, L i c ≠ 0)
    (s : Finset T) (G : T → (I → J) → A) (F : (I → J) → A)
    (indep : ∀ t ∈ s, ∀ (x : I → J), G t (update x (ρ t) c) = G t x)
    (form : ∀ x, F x = ∑ i ∈ s, L i (x (ρ i)) * G i x)
    (hz : ∀ x i, i ∈ s → x (ρ i) = c → F x = 0) :
    ∀ x, F x = 0 := by
  induction s using Finset.induction_on generalizing G F with
  | empty => simpa using form
  | @insert t s ht ih =>
    let H (i : T) (x : I → J) := L t c * G i x - L t (x (ρ t)) * G i (update x (ρ t) c)
    let P (x : I → J) := L t c * F x
    have hH (i : T) (hi : i ∈ s) (x : I → J) : H i (update x (ρ i) c) = H i x := by
      have hn : ρ t ≠ ρ i := fun e => ht (hρ e ▸ hi)
      unfold H
      rw [update_of_ne hn, update_comm hn.symm, indep i (mem_insert_of_mem hi),
        indep i (mem_insert_of_mem hi)]
    have hP (x : I → J) : P x = ∑ i ∈ s, L i (x (ρ i)) * H i x := by
      calc
        P x = L t c * F x - L t (x (ρ t)) * F (update x (ρ t) c) := by
          rw [hz _ t (mem_insert_self ..) (update_self ..), mul_zero, sub_zero]
        _ = _ := by
          rw [form, form, sum_insert ht, sum_insert ht, update_self, indep t (mem_insert_self ..),
            mul_add, mul_add, mul_left_comm (L t c) (L t (x (ρ t))), add_sub_add_left_eq_sub,
            mul_sum, mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro i hi
          have hn : ρ i ≠ ρ t := fun e => ht (hρ e ▸ hi)
          rw [update_of_ne hn]
          unfold H
          ring
    have hz' (x : I → J) (i : T) (hi : i ∈ s) (he : x (ρ i) = c) : P x = 0 := by
      unfold P
      rw [hz x i (mem_insert_of_mem hi) he, mul_zero]
    intro x
    exact (mul_eq_zero.mp (ih H P hH hP hz' x)).resolve_left (hL t)

variable [Fintype T]
def den (L : T → J → A) (c : J) := ∏ i, L i c
def scaled (L : T → J → A) (c : J) (t : T) (b : J) :=
  L t b * ∏ i ∈ univ.erase t, L i c

omit [IsDomain A] in
lemma scaled_self (t : T) : scaled L c t c = den L c :=
  mul_prod_erase _ (fun i => L i c) (mem_univ _)

omit [IsDomain A] in
lemma scaled_cross (t : T) (b : J) :
    scaled L c t b * L t c = den L c * L t b := by
  unfold scaled den
  rw [mul_assoc, prod_erase_mul _ (fun i => L i c) (mem_univ t), mul_comm]

lemma scaled_ne (hL : ∀ i j, L i j ≠ 0) (t : T) (b : J) : scaled L c t b ≠ 0 :=
  mul_ne_zero (hL t b) (prod_ne_zero_iff.mpr fun i _ => hL i c)

theorem replacement (hρ : Injective ρ) (hL : ∀ i, L i c ≠ 0)
    (G : T → (I → J) → A) (F : (I → J) → A)
    (indep : ∀ t, ∀ (x : I → J), G t (update x (ρ t) c) = G t x)
    (form : ∀ x, F x = ∑ i, L i (x (ρ i)) * G i x)
    (hz : ∀ x i j, i ≠ j → x (ρ i) = c → x (ρ j) = c → F x = 0)
    (x : I → J) :
    den L c * F x = ∑ i, scaled L c i (x (ρ i)) * F (update x (ρ i) c) := by
  let P (x : I → J) := den L c * F x -
    ∑ i, scaled L c i (x (ρ i)) * F (update x (ρ i) c)
  let H (i : T) (x : I → J) := den L c * G i x -
    (∏ j ∈ univ.erase i, L j c) * F (update x (ρ i) c)
  have hH (i : T) (_ : i ∈ univ) (x : I → J) : H i (update x (ρ i) c) = H i x := by
    unfold H
    rw [indep, update_idem]
  have hP (x : I → J) : P x = ∑ i, L i (x (ρ i)) * H i x := by
    unfold P
    rw [form x, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold scaled H
    ring
  have hz' (x : I → J) (i : T) (_ : i ∈ univ) (hi : x (ρ i) = c) : P x = 0 := by
    unfold P
    rw [sum_eq_single_of_mem i (mem_univ _), hi, scaled_self, ← hi, update_eq_self, sub_self]
    intro j _ hj
    rw [hz _ i j (Ne.symm hj) (by rw [update_of_ne (fun h => hj (hρ h.symm)), hi])
      (update_self ..), mul_zero]
  exact sub_eq_zero.mp (eliminate ρ L c hρ hL univ H P hH hP hz' x)

end MatchRank

#print axioms MatchRank.eliminate
#print axioms MatchRank.scaled_self
#print axioms MatchRank.scaled_cross
#print axioms MatchRank.scaled_ne
#print axioms MatchRank.replacement
