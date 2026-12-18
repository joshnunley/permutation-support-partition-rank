import Proportions
import Mathlib.GroupTheory.Perm.Sign

/-! Fix one reference bijection between row and column labels. The choice
only changes the global sign of the determinant. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}


def sgn (K : Type) [Field K] (e σ : I ≃ J) : K :=
  ((Equiv.Perm.sign (σ.trans e.symm) : ℤˣ) : ℤ)

def detTable (K : Type) [Field K] (e : I ≃ J) : Tensor K I J :=
  fun x => if h : Function.Bijective x then sgn K e (Equiv.ofBijective x h) else 0

omit [Fintype J] in
lemma sgn_ne (e σ : I ≃ J) : sgn K e σ ≠ 0 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign (σ.trans e.symm)) with h|h <;> simp [h]

omit [Fintype J] in
lemma sgn_switch (e σ : I ≃ J) {i j : I} (hne : i ≠ j) :
    sgn K e (switched σ i j) = -sgn K e σ := by
  have h : (switched σ i j).trans e.symm = (σ.trans e.symm : Equiv.Perm I) * Equiv.swap i j := rfl
  unfold sgn
  rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  simp

@[simp] lemma det_eq (e σ : I ≃ J) : detTable K e σ = sgn K e σ := by
  unfold detTable
  rw [dif_pos σ.bijective]
  exact congrArg _ (Equiv.ext fun _ => rfl)

lemma det_full (e : I ≃ J) : Full (detTable K e) := by
  intro x
  by_cases h : Function.Bijective x
  · exact iff_of_true (by rw [detTable, dif_pos h]; exact sgn_ne e _) h
  · rw [detTable, dif_neg h]
    exact iff_of_false (not_not.mpr rfl) h

def ScaledDet (e : I ≃ J) (f : Tensor K I J) :=
  ∃ w : I → J → K, (∀ i j, w i j ≠ 0) ∧
    ∀ x, f x = detTable K e x * ∏ i, w i (x i)

lemma ScaledDet.full {e : I ≃ J} (h : ScaledDet e f) : Full f := by
  obtain ⟨w,hw,he⟩ := h
  intro x
  rw [he]
  have hn : ∏ i, w i (x i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hw i _)
  rw [mul_ne_zero_iff, (det_full e x), and_iff_left hn]

omit [Fintype J] in
/-- Each step exchanges two positions away from a prescribed row. -/
lemma fixed_slot {A : Type} (g : (I ≃ J) → A)
    (step : ∀ σ (i j : Others a), i ≠ j → g σ = g (switched σ i.val j.val))
    (σ τ : I ≃ J) (ha : σ a = τ a) : g σ = g τ := by
  classical
  let bad (π : I ≃ J) := univ.filter fun i => π i ≠ τ i
  suffices ∀ k (π : I ≃ J), (bad π).card = k → π a = τ a → g π = g τ from
    this _ σ rfl ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro π hk hp
    by_cases he : π = τ
    · rw [he]
    have hne : ∃ i, π i ≠ τ i := by
      by_contra! h
      exact he (Equiv.ext h)
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj⟩ := π.surjective (τ i)
    have hij : i ≠ j := fun e => hi ((congrArg π e).trans hj)
    have hj' : π j ≠ τ j := fun e => hij (τ.injective (hj.symm.trans e))
    have hia : i ≠ a := fun e => hi (e.symm ▸ hp)
    have hja : j ≠ a := fun e => hj' (e.symm ▸ hp)
    let ρ := switched π i j
    have hρ : ρ i = τ i := (switched_left ..).trans hj
    have hsub : bad ρ ⊂ bad π := by
      constructor
      · intro x hx
        simp only [bad, mem_filter, mem_univ, true_and] at hx ⊢
        by_cases hxi : x = i
        · exact hxi.symm ▸ hi
        by_cases hxj : x = j
        · exact hxj.symm ▸ hj'
        exact fun h => hx ((switched_other π hxi hxj).trans h)
      · intro h
        have hb := h (show i ∈ bad π by simp [bad,hi])
        exact (mem_filter.mp hb).2 hρ
    have hlt : (bad ρ).card < k := (card_lt_card hsub).trans_eq hk
    have h' := step π ⟨i,hia⟩ ⟨j,hja⟩ (fun eq => hij (congrArg Subtype.val eq))
    exact h'.trans (ih _ hlt ρ rfl ((switched_other π hia.symm hja.symm).trans hp))

end MatchRank

#print axioms MatchRank.sgn_ne
#print axioms MatchRank.sgn_switch
#print axioms MatchRank.det_eq
#print axioms MatchRank.det_full
#print axioms MatchRank.ScaledDet.full
#print axioms MatchRank.fixed_slot
