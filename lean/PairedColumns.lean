import Cofactor

/-! Pair the columns in an arbitrary order. Apply the cofactor identity
once per pair, omitting the term belonging to the central row. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

open Function

def minorVal (K : Type) [Field K] (e : I ≃ J) (a : I) (t : Others a) (b d : J)
    (x : I → J) := detTable K e (update (update x a b) t.val d)

lemma leave_out (K : Type) [Field K] (e : I ≃ J) (x : I → J) (a : I) (b d v : J) :
    (∑ t : Others a, if x t.val = v then minorVal K e a t b d x else 0) =
      (if d = v then detTable K e (update x a b) else 0) -
      (if b = v then detTable K e (update x a d) else 0) := by
  have h := cofactor K e (update x a b) v d
  rw [← add_sum_erase _ _ (mem_univ a),
    sum_subtype _ (show ∀ i, i ∈ univ.erase a ↔ i ≠ a by simp)] at h
  rw [← h, cofTerm, update_self, update_idem, add_sub_cancel_left]
  apply sum_congr rfl
  intro t _
  rw [cofTerm, update_of_ne t.prop]
  rfl

namespace Pairing
variable {k : ℕ} (p : Fin k × Bool ≃ J)

def mate (c : J) := p ((p.symm c).1, !(p.symm c).2)
def side (K : Type) [Field K] (c : J) : K := if (p.symm c).2 then -1 else 1
def first (i : Fin k) := p (i,false)
def last (i : Fin k) := p (i,true)

def B (K : Type) [Field K] (u v : J) : K := if v = mate p u then side p K u else 0

def G (K : Type) [Field K] (e : I ≃ J) (a : I) (t : Others a) (x : I → J) : K :=
  ∑ i, minorVal K e a t (first p i) (last p i) x

lemma recover (K : Type) [Field K] (e : I ≃ J) (a : I) (x : I → J) :
    side p K (x a) *
      (∑ i, ((if last p i = mate p (x a) then detTable K e (update x a (first p i)) else 0) -
        (if first p i = mate p (x a) then detTable K e (update x a (last p i)) else 0))) =
      detTable K e x := by
  obtain ⟨⟨i,b⟩,hi⟩ := p.surjective (x a)
  have hup : update x a (p (i,b)) = x := by rw [hi, update_eq_self]
  cases b <;> simp [← hi, side, first, last, mate, p.injective.eq_iff, hup]

theorem formula (K : Type) [Field K] (e : I ≃ J) (a : I) (x : I → J) :
    detTable K e x = ∑ t : Others a, B p K (x a) (x t.val) * G p K e a t x := by
  rw [← recover p K e a x]
  simp_rw [← leave_out]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t _
  unfold B G
  by_cases h : x t.val = mate p (x a) <;> simp [h]

lemma outside (K : Type) [Field K] (e : I ≃ J) (a : I) (t : Others a) (x y : I → J)
    (h : ∀ i, i ≠ a → i ≠ t.val → x i = y i) : G p K e a t x = G p K e a t y := by
  apply sum_congr rfl
  intro i _
  unfold minorVal
  apply congrArg (detTable K e)
  funext u
  by_cases hu : u = t.val
  · rw [hu, update_self, update_self]
  rw [update_of_ne hu, update_of_ne hu]
  by_cases ha : u = a
  · rw [ha,update_self,update_self]
  rw [update_of_ne ha,update_of_ne ha,h _ ha hu]

end Pairing
end MatchRank

#print axioms MatchRank.leave_out
#print axioms MatchRank.Pairing.recover
#print axioms MatchRank.Pairing.formula
#print axioms MatchRank.Pairing.outside
