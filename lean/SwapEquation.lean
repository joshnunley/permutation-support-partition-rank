import CentralRow

/-! Duplicate one leaf column. Replacing either occurrence by the missing
column gives the only two surviving terms of the replacement identity. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

open MvPolynomial Function

def switched (σ : I ≃ J) (i j : I) := (Equiv.swap i j).trans σ

section
omit [Fintype I] [Fintype J]

@[simp] lemma switched_left (σ : I ≃ J) (i j : I) : switched σ i j i = σ j :=
  congrArg σ (Equiv.swap_apply_left ..)

@[simp] lemma switched_right (σ : I ≃ J) (i j : I) : switched σ i j j = σ i :=
  congrArg σ (Equiv.swap_apply_right ..)

lemma switched_other (σ : I ≃ J) {i j k : I} (hi : k ≠ i) (hj : k ≠ j) : switched σ i j k = σ k :=
  congrArg σ (Equiv.swap_apply_of_ne_of_ne hi hj)

lemma two_updates (σ : I ≃ J) {i j : I} (h : i ≠ j) :
    update (update σ i (σ j)) j (σ i) = switched σ i j := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [update_of_ne h, update_self, switched_left]
  by_cases hj : k = j
  · subst k
    rw [update_self, switched_right]
  rw [update_of_ne hj, update_of_ne hi, switched_other _ hi hj]

end

lemma two_summands {A T : Type} [AddCommMonoid A] [Fintype T] (g : T → A)
    {i j : T} (hne : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → g k = 0) :
    ∑ k, g k = g i + g j := by
  rw [← add_sum_erase _ _ (mem_univ i), sum_eq_single_of_mem j (by simp [hne.symm])]
  exact fun k hk hkj => h k (mem_erase.mp hk).1 hkj

namespace StarForm
variable (s : StarForm f a)

theorem swap (hf : Full f) (hl : ∀ i j, s.lin i j ≠ 0)
    (σ : I ≃ J) {i j : Others a} (hne : i ≠ j) :
    C (f σ) * scaled s.lin (σ i.val) i (σ j.val) +
    C (f (switched σ i.val j.val)) * scaled s.lin (σ i.val) j (σ j.val) = 0 := by
  have hij : i.val ≠ j.val := fun e => hne (Subtype.ext e)
  let x := update σ i.val (σ j.val)
  have hxi : x i.val = σ j.val := update_self ..
  have hxj : x j.val = σ j.val := update_of_ne hij.symm ..
  have hx := hf.collision x hne (hxi.trans hxj.symm)
  have he := s.replace hf hl (σ i.val) x
  rw [hx, mul_zero, two_summands _ hne] at he
  · have hi : update x i.val (σ i.val) = σ := by unfold x; rw [update_idem, update_eq_self]
    have hj : update x j.val (σ i.val) = switched σ i.val j.val := two_updates _ hij
    rw [hi, hj, hxi, hxj, hf.center, hf.center, switched_other σ i.prop.symm j.prop.symm] at he
    apply mul_right_cancel₀ (X_ne_zero (R := K) (σ a))
    rw [zero_mul, he]
    ring
  · intro k hki hkj
    have hi : i.val ≠ k.val := fun e => hki (Subtype.ext e.symm)
    have hj : j.val ≠ k.val := fun e => hkj (Subtype.ext e.symm)
    apply mul_eq_zero_of_right
    apply hf.collision _ hne
    rw [update_of_ne hi, update_of_ne hj, hxi, hxj]

end StarForm
end MatchRank

#print axioms MatchRank.switched_left
#print axioms MatchRank.switched_right
#print axioms MatchRank.switched_other
#print axioms MatchRank.two_updates
#print axioms MatchRank.two_summands
#print axioms MatchRank.StarForm.swap
