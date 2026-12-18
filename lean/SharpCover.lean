import SwapCount

/-! The equality case in the covering argument. Every cut has a pair
on one side, and each weight assignment balances exactly one cut. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

lemma split_arith {s t n : ℕ} (h : s + t = n) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    2 * (n - 1) ≤ s * t + 2 ∧ (s * t + 2 ≤ 2 * (n - 1) → s = 2 ∨ t = 2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_mul, mul_add, mul_add]
  constructor
  · omega
  · intro he
    have hz : a * b = 0 := by omega
    rcases Nat.mul_eq_zero.mp hz with ha | hb <;> omega

lemma cap (hn : 1 < n) (hc : Fintype.card I = n) (S : Finset I)
    (hs : S.Nonempty) (ht : (rest S).Nonempty) (hpos : (good n S).Nonempty) :
    (n - 1) * (good n S).card ≤ Fintype.card (I ≃ Mu n) ∧
    ((n - 1) * (good n S).card = Fintype.card (I ≃ Mu n) →
      S.card = 2 ∨ (rest S).card = 2) := by
  obtain ⟨e,he⟩ := hpos
  have hb := mem_good.mp he
  obtain ⟨h₁,h₂⟩ := split_arith ((card_rest S).trans hc) (hb.size hs)
    (((balanced_rest hn).mpr hb).size ht)
  have hd := swaps n S
  constructor
  · have h := (Nat.mul_le_mul_right _ h₁).trans hd
    rw [mul_assoc] at h
    omega
  · intro heq
    apply h₂
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ⟨e,he⟩)
    rwa [mul_assoc 2, heq]

section
variable {T A : Type} [Fintype A] (t : Finset T) (F : T → Finset A)

lemma cover_count (d : ℕ) (ha : 0 < Fintype.card A) (ht : t.card ≤ d)
    (hc : ∀ a, ∃ i ∈ t, a ∈ F i) (hb : ∀ i ∈ t, d * (F i).card ≤ Fintype.card A) :
    t.card = d ∧ (∀ i ∈ t, d * (F i).card = Fintype.card A) ∧
      ∀ a, (t.filter (fun i => a ∈ F i)).card = 1 := by
  let m := Fintype.card A
  let v (a : A) := (t.filter fun i => a ∈ F i).card
  have hv (a : A) (_ : a ∈ univ) : 1 ≤ v a := by
    obtain ⟨i,hi,ha⟩ := hc a
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩⟩
  have e : ∑ a, v a = ∑ i ∈ t, (F i).card := by
    have e₁ (a : A) : v a = ∑ i ∈ t, if a ∈ F i then 1 else 0 := by simp [v, sum_boole]
    simp_rw [e₁]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp
  have h₁ : m ≤ ∑ a, v a := by simpa [m] using sum_le_sum hv
  have h₂ : d * (∑ a, v a) ≤ t.card * m := by
    rw [e, mul_sum]
    simpa [m] using sum_le_sum hb
  have h₃ : d * m ≤ t.card * m := (Nat.mul_le_mul_left _ h₁).trans h₂
  have he : t.card = d := le_antisymm ht (Nat.le_of_mul_le_mul_right h₃ ha)
  have hd : 0 < d := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp ha
    obtain ⟨i,hi,_⟩ := hc x
    exact lt_of_lt_of_le (card_pos.mpr ⟨i,hi⟩) ht
  rw [he] at h₂
  have eq := le_antisymm h₁ (Nat.le_of_mul_le_mul_left h₂ hd)
  refine ⟨he,?_,?_⟩
  · apply (sum_eq_sum_iff_of_le hb).mp
    rw [← mul_sum, ← e, ← eq, sum_const, smul_eq_mul, he]
  · have hh := (sum_eq_sum_iff_of_le hv).mp (by simpa [m] using eq)
    exact fun a => (hh a (mem_univ a)).symm

end
end MatchRank

#print axioms MatchRank.split_arith
#print axioms MatchRank.cap
#print axioms MatchRank.cover_count
