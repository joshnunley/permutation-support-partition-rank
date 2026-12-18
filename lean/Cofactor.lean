import Normalize

/-! A cofactor identity on basis rows. If the inserted column differs
from the selected column, the two possible contributions cancel. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

open Function

lemma det_exchange (K : Type) [Field K] (e : I ≃ J) (x : I → J)
    {d : J} {i j : I} (hne : i ≠ j) (hx : x i = x j)
    (hb : Bijective (update x i d)) :
    detTable K e (update x j d) = -detTable K e (update x i d) := by
  let σ : I ≃ J := Equiv.ofBijective (update x i d) hb
  have he : update x j d = switched σ i j := by
    funext k
    by_cases hi : k = i
    · subst k
      rw [switched_left,update_of_ne hne]
      change x i = update x i d j
      rw [update_of_ne hne.symm,hx]
    by_cases hj : k = j
    · subst k
      rw [switched_right, update_self]
      change d = update x i d i
      rw [update_self]
    rw [switched_other _ hi hj, update_of_ne hj]
    change x k = update x i d k
    rw [update_of_ne hi]
  rw [he]
  change detTable K e (switched σ i j) = -detTable K e σ
  rw [det_eq, det_eq, sgn_switch _ _ hne]

def cofTerm (K : Type) [Field K] (e : I ≃ J) (x : I → J) (v d : J) (i : I) : K :=
  if x i = v then detTable K e (update x i d) else 0

lemma cofactor (K : Type) [Field K] (e : I ≃ J) (x : I → J) (v d : J) :
    ∑ i, cofTerm K e x v d i = if d = v then detTable K e x else 0 := by
  by_cases hd : d = v
  · subst d
    rw [if_pos rfl]
    have h (i : I) : cofTerm K e x v v i = if x i = v then detTable K e x else 0 := by
      by_cases hv : x i = v
      · rw [cofTerm, if_pos hv, if_pos hv, ← hv, update_eq_self]
      · simp [cofTerm, hv]
    simp_rw [h]
    by_cases hne : detTable K e x = 0
    · simp [hne]
    have hb := (det_full e _).mp hne
    obtain ⟨i,hi⟩ := hb.2 v
    rw [sum_eq_single_of_mem i (mem_univ _), if_pos hi]
    intro j _ hj
    exact if_neg (fun h => hj (hb.1 (h.trans hi.symm)))
  rw [if_neg hd]
  by_cases hz : ∀ i, cofTerm K e x v d i = 0
  · simp [hz]
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have hv : x i = v := by
    by_contra h
    exact hi (if_neg h)
  rw [cofTerm, if_pos hv] at hi
  have hb := (det_full e _).mp hi
  obtain ⟨j,hj⟩ := hb.2 v
  have hji : j ≠ i := fun h => hd (by subst j; rwa [update_self] at hj)
  rw [update_of_ne hji] at hj
  rw [two_summands _ hji.symm]
  · rw [cofTerm, cofTerm, if_pos hv, if_pos hj,
      det_exchange K e x hji.symm (hv.trans hj.symm) hb, add_neg_cancel]
  · intro k hki hkj
    apply if_neg
    intro h
    apply hkj
    apply hb.1
    rw [update_of_ne hki, update_of_ne hji, h, hj]

end MatchRank

#print axioms MatchRank.det_exchange
#print axioms MatchRank.cofactor
