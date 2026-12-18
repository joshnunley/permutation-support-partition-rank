import Permanent

/-! Read the scalar ratios in a star over the original field.
All cancellations below are in a polynomial domain, with no evaluation
at a "generic" element of the base field. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

open MvPolynomial

omit [Fintype I] [Fintype J] in
lemma Full.ne (hf : Full f) (σ : I ≃ J) : f σ ≠ 0 := (hf _).mpr σ.bijective

namespace StarForm
variable (s : StarForm f a) (hf : Full f) (hl : ∀ i j, s.lin i j ≠ 0)
include hf hl

theorem proportions (hj : Fintype.card J = Fintype.card I) (c : J)
    (t i : Others a) (d : J) :
    ∃ r : K, r ≠ 0 ∧ scaled s.lin c i d = C r * scaled s.lin c t d := by
  by_cases hit : i = t
  · exact ⟨1,one_ne_zero, by simp [hit]⟩
  by_cases hcd : c = d
  · subst d
    exact ⟨1,one_ne_zero, by simp [scaled_self]⟩
  obtain ⟨σ,hi,ht⟩ := send_pair hj (show i.val ≠ t.val from fun h => hit (Subtype.ext h)) hcd
  let τ := switched σ i.val t.val
  refine ⟨-(f τ / f σ), neg_ne_zero.mpr (div_ne_zero (hf.ne τ) (hf.ne σ)), ?_⟩
  have h := s.swap hf hl σ hit
  rw [hi, ht] at h
  apply mul_left_cancel₀ (show C (f σ) ≠ (0 : MvPolynomial J K) from
    fun e => hf.ne _ (C_injective _ _ (e.trans (map_zero C).symm)))
  rw [← mul_assoc (C (f σ)) (C _), ← map_mul, mul_neg,
    mul_div_cancel₀ _ (hf.ne σ), map_neg, neg_mul]
  exact eq_neg_of_add_eq_zero_left h

lemma raw_swap (σ : I ≃ J) {i j : Others a} (hne : i ≠ j) :
    C (f σ) * s.lin i (σ j.val) * s.lin j (σ i.val) +
    C (f (switched σ i.val j.val)) * s.lin j (σ j.val) * s.lin i (σ i.val) = 0 := by
  let b := σ i.val
  let d := σ j.val
  have hd : den s.lin b ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hl i b)
  apply mul_left_cancel₀ hd
  have h := s.swap hf hl σ hne
  rw [mul_zero]
  linear_combination
    s.lin i b * s.lin j b * h -
    C (f σ) * s.lin j b * scaled_cross s.lin b i d -
    C (f (switched σ i.val j.val)) * s.lin i b * scaled_cross s.lin b j d

lemma scaled_swap (c : J) (σ : I ≃ J) {i j : Others a} (hne : i ≠ j) :
    C (f σ) * scaled s.lin c i (σ j.val) * scaled s.lin c j (σ i.val) +
    C (f (switched σ i.val j.val)) * scaled s.lin c j (σ j.val) * scaled s.lin c i (σ i.val) = 0 := by
  have lift (p q a b d e x y : MvPolynomial J K) (h : p * a * b + q * d * e = 0) :
      p * (a * x) * (b * y) + q * (d * y) * (e * x) = 0 := by
    linear_combination x * y * h
  unfold scaled
  exact lift _ _ _ _ _ _ _ _ (s.raw_swap hf hl σ hne)

theorem field_weights (hj : Fintype.card J = Fintype.card I) (c : J) (t : Others a) :
    ∃ r : Others a → J → K, (∀ i d, r i d ≠ 0) ∧
    ∀ (σ : I ≃ J) (i j : Others a), i ≠ j →
      f σ * r i (σ j.val) * r j (σ i.val) +
      f (switched σ i.val j.val) * r j (σ j.val) * r i (σ i.val) = 0 := by
  choose r hr he using s.proportions hf hl hj c t
  refine ⟨r,hr,?_⟩
  intro σ i j hij
  have h := s.scaled_swap hf hl c σ hij
  rw [he i _, he j _, he j _, he i _] at h
  apply C_injective J K
  apply mul_right_cancel₀ (mul_ne_zero (scaled_ne _ c hl t (σ j.val))
    (scaled_ne _ c hl t (σ i.val)))
  simp only [map_add, map_mul, map_zero, zero_mul]
  linear_combination h

end StarForm
end MatchRank

#print axioms MatchRank.Full.ne
#print axioms MatchRank.StarForm.proportions
#print axioms MatchRank.StarForm.raw_swap
#print axioms MatchRank.StarForm.scaled_swap
#print axioms MatchRank.StarForm.field_weights
