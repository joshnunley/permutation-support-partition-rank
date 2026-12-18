import Restriction
import Eliminate
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Contract the central slot with a vector of indeterminates.
No field extension or generic-point assertion is required. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

open MvPolynomial Function

def line (g : J → K) : MvPolynomial J K := ∑ b, C (g b) * X b

lemma line_ne {g : J → K} (h : ∃ b, g b ≠ 0) : line g ≠ 0 := by
  obtain ⟨b,hb⟩ := h
  intro e
  have he := congrArg (MvPolynomial.eval (fun j => if j = b then (1 : K) else 0)) e
  simp [line, mul_ite] at he
  exact hb he

def centerValue (f : Tensor K I J) (a : I) (x : I → J) : MvPolynomial J K :=
  line (fun b => f (update x a b))

omit [Fintype I] in
lemma Full.collision (hf : Full f) (x : I → J) {i j : Others a}
    (hne : i ≠ j) (he : x i.val = x j.val) : centerValue f a x = 0 := by
  apply sum_eq_zero
  intro b _
  have hz : f (update x a b) = 0 := by
    by_contra h
    apply hne
    apply Subtype.ext
    apply ((hf _).mp h).1
    rw [update_of_ne i.prop, update_of_ne j.prop, he]
  simp only [hz, map_zero, zero_mul]

omit [Fintype I] in
lemma Full.center (hf : Full f) (σ : I ≃ J) (a : I) :
    centerValue f a σ = C (f σ) * X (σ a) := by
  unfold centerValue line
  rw [sum_eq_single_of_mem (σ a) (mem_univ _)]
  · simp only [update_eq_self]
  intro b _ hb
  have hz : f (update σ a b) = 0 := by
    by_contra h
    have hn : σ.symm b ≠ a := fun e => hb ((σ.apply_symm_apply b).symm.trans (congrArg σ e))
    apply hn
    apply ((hf _).mp h).1
    rw [update_of_ne hn, update_self, σ.apply_symm_apply]
  simp only [hz, map_zero, zero_mul]

namespace StarForm
variable (s : StarForm f a)

def lin (t : Others a) (j : J) : MvPolynomial J K :=
  line (fun u => s.B t u j)

def rem (t : Others a) (x : I → J) : MvPolynomial J K := C (s.G t x)

lemma at_center (x : I → J) :
    centerValue f a x = ∑ i : Others a, s.lin i (x i.val) * s.rem i x := by
  unfold centerValue line
  simp only [s.formula, map_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  unfold lin line rem
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  have hG : s.G t (update x a b) = s.G t x :=
    s.outside t _ _ (fun i hi _ => update_of_ne hi ..)
  rw [update_self, update_of_ne t.prop, hG, map_mul, mul_right_comm]

lemma lin_ne (hf : Full f) (hn : 3 < Fintype.card I) (hev : Even (Fintype.card I))
    (hj : Fintype.card J = Fintype.card I) (t : Others a) (j : J) : s.lin t j ≠ 0 :=
  line_ne (s.column hf hn hev hj t j)

lemma replace (hf : Full f) (hl : ∀ i j, s.lin i j ≠ 0) (c : J) (x : I → J) :
    den s.lin c * centerValue f a x =
      ∑ i : Others a, scaled s.lin c i (x i.val) * centerValue f a (update x i.val c) := by
  refine replacement Subtype.val s.lin c Subtype.val_injective (fun i => hl i c)
    s.rem (centerValue f a) ?_ s.at_center ?_ x
  · intro t y
    exact congrArg C (s.outside t _ _ (fun i _ hi => update_of_ne hi ..))
  · intro y i j hij hi hj
    exact hf.collision y hij (hi.trans hj.symm)

end StarForm
end MatchRank

#print axioms MatchRank.line_ne
#print axioms MatchRank.Full.collision
#print axioms MatchRank.Full.center
#print axioms MatchRank.StarForm.at_center
#print axioms MatchRank.StarForm.lin_ne
#print axioms MatchRank.StarForm.replace
