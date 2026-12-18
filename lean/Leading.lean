import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Lex
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Abel
import WeightGrid

/-! Counting pivot monomials by ordinary row reduction. -/
noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank

abbrev Poly (K V : Type) [Field K] := AddMonoidAlgebra K (Ex V)

variable {K V L : Type} [Field K] [LinearOrder L]

def Leads (ord : Ex V → L) (p : Poly K V) (x : Ex V) : Prop :=
  p.coeff x ≠ 0 ∧ ∀ y, p.coeff y ≠ 0 → ord y ≤ ord x

def Pivot (ord : Ex V → L) (M : Submodule K (Poly K V)) (x : Ex V) : Prop :=
  ∃ p ∈ M, Leads ord p x

lemma leading_exists (ord : Ex V → L) {p : Poly K V} (hp : p ≠ 0) :
    ∃ x, Leads ord p x := by
  obtain ⟨x, hx, hm⟩ := p.coeff.support.exists_max_image ord
    (Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hp))
  exact ⟨x, Finsupp.mem_support_iff.mp hx, fun y hy => hm y (Finsupp.mem_support_iff.mpr hy)⟩

def readOut (M : Submodule K (Poly K V)) (x : Ex V) : M →ₗ[K] K where
  toFun p := p.val.coeff x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pivot_count (ord : Ex V → L) (inj : Function.Injective ord)
    (M : Submodule K (Poly K V)) (s : Finset (Ex V))
    (hs : ∀ p ∈ M, ∀ x, p.coeff x ≠ 0 → x ∈ s) :
    FiniteDimensional K M ∧ finrank K M = (s.filter (Pivot ord M)).card := by
  let t := s.filter (Pivot ord M)
  let f : M →ₗ[K] (t → K) := LinearMap.pi (fun i => readOut M i.val)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro p hp
    by_contra hn
    obtain ⟨x, hx⟩ := leading_exists ord (show p.val ≠ 0 from fun e => hn (Subtype.ext e))
    have ht : x ∈ t := mem_filter.mpr ⟨hs _ p.prop x hx.1, p.val, p.prop, hx⟩
    exact hx.1 (congrFun hp ⟨x, ht⟩)
  have : FiniteDimensional K M := FiniteDimensional.of_injective f hf
  refine ⟨this, le_antisymm ?_ ?_⟩
  · simpa [Module.finrank_pi, t] using LinearMap.finrank_le_finrank_of_injective hf
  have hpiv (i : t) : ∃ p : M, Leads ord p.val i.val := by
    obtain ⟨p,hp,h⟩ := (mem_filter.mp i.prop).2
    exact ⟨⟨p,hp⟩, h⟩
  choose p hp using hpiv
  have hli : LinearIndependent K p := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hi
    let u := univ.filter (fun j => c j ≠ 0)
    obtain ⟨j,hj,hm⟩ := u.exists_max_image (fun j => ord j.val)
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have he := congrArg (readOut M j.val) hc
    rw [map_sum, sum_eq_single j, map_smul, smul_eq_mul, map_zero] at he
    · exact mul_ne_zero (mem_filter.mp hj).2 (hp j).1 he
    · intro k _ hk
      rw [map_smul, smul_eq_mul]
      by_cases h : c k = 0
      · rw [h, zero_mul]
      · apply mul_eq_zero_of_right
        by_contra he
        have h1 : ord k.val ≤ ord j.val := hm _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        have h2 := (hp k).2 _ he
        exact hk (Subtype.ext (inj (le_antisymm h1 h2)))
    · exact fun h => (h (mem_univ _)).elim
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

end MatchRank

#print axioms MatchRank.leading_exists
#print axioms MatchRank.pivot_count
