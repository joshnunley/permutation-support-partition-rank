import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finsupp.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Minimal
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
A finite Hilbert numerator for any upward closed family of exponent vectors.
We only use its action on test functions. In particular no convergence of a
multivariate series, and no map from the coefficient field to ℂ, is needed.
-/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank

variable {A B : Type}

def test (k : A →₀ ℂ) (φ : A → ℂ) : ℂ := k.sum fun a z => z * φ a

@[simp] lemma test_zero (φ : A → ℂ) : test 0 φ = 0 := Finsupp.sum_zero_index

@[simp] lemma test_single (a : A) (z : ℂ) (φ : A → ℂ) :
    test (Finsupp.single a z) φ = z * φ a :=
  Finsupp.sum_single_index (zero_mul _)

lemma test_sub (k l : A →₀ ℂ) (φ : A → ℂ) :
    test (k - l) φ = test k φ - test l φ :=
  Finsupp.sum_sub_index (fun _ _ _ => sub_mul ..)

lemma test_add (k l : A →₀ ℂ) (φ : A → ℂ) :
    test (k + l) φ = test k φ + test l φ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

lemma test_map (f : A → B) (k : A →₀ ℂ) (φ : B → ℂ) :
    test (k.mapDomain f) φ = test k (fun a => φ (f a)) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

lemma test_congr {k : A →₀ ℂ} {φ ψ : A → ℂ} (h : ∀ a ∈ k.support, φ a = ψ a) :
    test k φ = test k ψ :=
  Finsupp.sum_congr fun a ha => congrArg (k a * ·) (h a ha)

/-- Uniqueness of a finite expansion against any triangular kernel. -/
lemma unique_test [PartialOrder B] (f : A → B) (p : B → B → ℂ)
    (diag : ∀ b, p b b = 1) (tri : ∀ a b, p a b ≠ 0 → a ≤ b)
    (k : A →₀ ℂ) (h : ∀ b, test k (fun a => p (f a) b) = 0)
    (φ : B → ℂ) : test k (fun a => φ (f a)) = 0 := by
  rw [← test_map]
  suffices e : k.mapDomain f = 0 by rw [e, test_zero]
  by_contra hk
  obtain ⟨b, hb, hm⟩ := (k.mapDomain f).support.finite_toSet.exists_minimal
    (Finsupp.support_nonempty_iff.mpr hk)
  have hz : test (k.mapDomain f) (fun a => p a b) = 0 := by rw [test_map, h]
  unfold test at hz
  rw [Finsupp.sum_eq_single b] at hz
  · simp only [diag, mul_one] at hz
    exact Finsupp.mem_support_iff.mp hb hz
  · intro a ha hne
    have hd : p a b = 0 := by
      by_contra hp
      exact hne (le_antisymm (tri _ _ hp) (hm (Finsupp.mem_support_iff.mpr ha) (tri _ _ hp)))
    exact mul_eq_zero_of_right _ hd
  · intro
    exact zero_mul _

def bit (p : Prop) : ℂ := if p then 1 else 0

lemma bit_ne {p : Prop} (h : bit p ≠ 0) : p := by
  by_contra hn
  simp [bit, hn] at h

variable {V : Type}

abbrev Ex (V : Type) := V → ℕ

def cone (x a : Ex V) := bit (a ≤ x)

lemma finite_cones (s : Finset (Ex V)) :
    ∃ k : Ex V →₀ ℂ, ∀ x, test k (cone x) = bit (∃ a ∈ s, a ≤ x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x => by simp [bit]⟩
  | @insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨Finsupp.single a 1 + k - k.mapDomain (fun b => a ⊔ b), fun x => ?_⟩
    rw [test_sub, test_add, test_map, test_single, hk]
    by_cases h : a ≤ x
    · have he : (fun b => cone x (a ⊔ b)) = cone x := by
        funext b
        simp [cone, sup_le_iff, h]
      rw [he, hk]
      simp [cone, bit, h]
    · have he : test k (fun b => cone x (a ⊔ b)) = 0 := by
        simp [test, Finsupp.sum, cone, bit, sup_le_iff, h]
      rw [he]
      simp [cone, bit, h]

lemma numerator [Finite V] (U : Ex V → Prop) (hu : ∀ a b, a ≤ b → U a → U b) :
    ∃ k : Ex V →₀ ℂ, ∀ x, test k (cone x) = bit (U x) := by
  have hf : {a | Minimal U a}.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hn hab
    exact hn (le_antisymm hab (hb.2 ha.1 hab))
  obtain ⟨k, hk⟩ := finite_cones hf.toFinset
  refine ⟨k, fun x => ?_⟩
  rw [hk]
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨a, ha, hx⟩
    exact hu _ _ hx (hf.mem_toFinset.mp ha).1
  · intro hx
    obtain ⟨a, ha, hm⟩ := exists_minimal_le_of_wellFoundedLT U x hx
    exact ⟨a, hf.mem_toFinset.mpr hm, ha⟩

/-- Suppress the coordinates used in an annihilating monomial. -/
def away (w x : Ex V) : Ex V := fun v => if w v = 0 then x v else 0

lemma suppress {J I : Ex V → Prop} {k l : Ex V →₀ ℂ} {w : Ex V}
    (hj : ∀ x, test k (cone x) = bit (J x)) (hi : ∀ x, test l (cone x) = bit (I x))
    (sub : ∀ x, I x → J x) (hit : ∀ x, J x → I (x + w))
    (φ : Ex V → ℂ) (hφ : ∀ a, φ (away w a) = φ a) :
    test (k - l) φ = 0 := by
  have ht : ∀ x, test (k - l) (fun a => cone x (away w a)) = 0 := by
    intro x
    let t : Ex V := (k.support ∪ l.support).sup id
    let b : Ex V := fun v => if w v = 0 then x v else t v
    have hb (a : Ex V) (ha : a ≤ t) : away w a ≤ x ↔ a ≤ b := by
      constructor
      · intro hh v
        by_cases e : w v = 0
        · simpa [away, b, e] using hh v
        · simpa [b, e] using ha v
      · intro hh v
        by_cases e : w v = 0
        · simpa [away, b, e] using hh v
        · simp [away, e]
    have hb' (a : Ex V) (ha : a ≤ t) : a ≤ b + w ↔ a ≤ b := by
      constructor
      · intro hh v
        by_cases e : w v = 0
        · simpa [e] using hh v
        · simpa [b, e] using ha v
      · exact fun h v => le_trans (h v) (Nat.le_add_right _ _)
    have kg (a : Ex V) (ha : a ∈ k.support) : a ≤ t :=
      Finset.le_sup (f := id) (mem_union_left _ ha)
    have lg (a : Ex V) (ha : a ∈ l.support) : a ≤ t :=
      Finset.le_sup (f := id) (mem_union_right _ ha)
    have eq : I b ↔ J b := by
      refine ⟨sub b, fun h => ?_⟩
      have e : bit (I (b + w)) = bit (I b) := by
        rw [← hi, ← hi]
        exact test_congr fun a ha => congrArg bit (propext (hb' a (lg a ha)))
      apply bit_ne
      rw [← e]
      simp [bit, hit _ h]
    rw [test_sub]
    have hs (r : Ex V →₀ ℂ) (hr : ∀ a ∈ r.support, a ≤ t) :
        test r (fun a => cone x (away w a)) = test r (cone b) :=
      test_congr fun a ha => congrArg bit (propext (hb a (hr a ha)))
    rw [hs k kg, hs l lg, hj, hi, eq, sub_self]
  have h := unique_test (away w) (fun a b => cone b a)
    (fun b => by simp [cone, bit]) (fun _ _ => bit_ne) _ ht φ
  simpa only [hφ] using h

end MatchRank

#print axioms MatchRank.test_zero
#print axioms MatchRank.test_single
#print axioms MatchRank.test_sub
#print axioms MatchRank.test_add
#print axioms MatchRank.test_map
#print axioms MatchRank.test_congr
#print axioms MatchRank.unique_test
#print axioms MatchRank.bit_ne
#print axioms MatchRank.finite_cones
#print axioms MatchRank.numerator
#print axioms MatchRank.suppress
