import Numerator
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Transport a finite numerator through a positive grading with finite fibers. -/
noncomputable section
open scoped Classical
open Finset
namespace MatchRank

variable {V D : Type} [AddCommGroup D] [PartialOrder D]

structure Grade (V D : Type) [AddCommGroup D] [PartialOrder D] where
  wt : Ex V →+ D
  pos : ∀ a, 0 ≤ wt a
  nz : ∀ a, wt a = 0 → a = 0
  fin : ∀ d, {a | wt a = d}.Finite

namespace Grade
variable (g : Grade V D)

def fiber (d : D) := (g.fin d).toFinset

@[simp] lemma mem {d : D} {a : Ex V} : a ∈ g.fiber d ↔ g.wt a = d :=
  (g.fin d).mem_toFinset

@[simp] lemma fiber_zero : g.fiber 0 = {0} := by
  ext a
  rw [mem, mem_singleton]
  exact ⟨g.nz _, fun h => h ▸ map_zero g.wt⟩

def series (k : Ex V →₀ ℂ) (d : D) := test k (fun a => (g.fiber (d - g.wt a)).card)

lemma plus_back {a x : Ex V} (h : a ≤ x) : x - a + a = x :=
  funext fun i => Nat.sub_add_cancel (h i)

lemma series_cone (d : D) (a : Ex V) :
    ∑ x ∈ g.fiber d, cone x a = ((g.fiber (d - g.wt a)).card : ℂ) := by
  unfold cone bit
  rw [sum_boole]
  apply congrArg Nat.cast
  refine card_bij' (fun x _ => x - a) (fun y _ => y + a) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, ha⟩ := mem_filter.mp hx
    rw [mem, eq_sub_iff_add_eq, ← map_add, plus_back ha, (g.mem.mp hx)]
  · intro y hy
    refine mem_filter.mpr ⟨?_, le_add_self⟩
    rw [mem, map_add, g.mem.mp hy, sub_add_cancel]
  · intro x hx
    exact plus_back (mem_filter.mp hx).2
  · intro y _
    exact funext fun i => Nat.add_sub_cancel (y i) (a i)

lemma from_cones (k : Ex V →₀ ℂ) (d : D) :
    g.series k d = ∑ x ∈ g.fiber d, test k (cone x) := by
  unfold series test Finsupp.sum
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, g.series_cone]

lemma series_of (k : Ex V →₀ ℂ) (U : Ex V → Prop) (h : ∀ x, test k (cone x) = bit (U x))
    (d : D) : g.series k d = (((g.fiber d).filter U).card : ℂ) := by
  rw [g.from_cones]
  simp only [h, bit, sum_boole]

lemma series_sub (k l : Ex V →₀ ℂ) (d : D) :
    g.series (k - l) d = g.series k d - g.series l d := test_sub ..

lemma series_shift (k : Ex V →₀ ℂ) (b : Ex V) (d : D) :
    g.series (k.mapDomain (b + ·)) d = g.series k (d - g.wt b) := by
  unfold series
  rw [test_map]
  apply test_congr
  intro a _
  rw [map_add, sub_add_eq_sub_sub]

lemma series_one (d : D) :
    g.series (Finsupp.single 0 1) d = ((g.fiber d).card : ℂ) := by
  simp [series]

variable [IsOrderedAddMonoid D]

lemma determine {k l : Ex V →₀ ℂ} (h : ∀ d, g.series k d = g.series l d) (φ : D → ℂ) :
    test k (fun a => φ (g.wt a)) = test l (fun a => φ (g.wt a)) := by
  rw [← sub_eq_zero, ← test_sub]
  apply unique_test g.wt (fun a b => ((g.fiber (b - a)).card : ℂ)) _ _ _ _ φ
  · intro b
    simp
  · intro a b hp
    apply le_of_sub_nonneg
    obtain ⟨x, hx⟩ := card_ne_zero.mp (show (g.fiber (b - a)).card ≠ 0 from
      fun e => hp (by simp only [e, Nat.cast_zero]))
    rw [← g.mem.mp hx]
    exact g.pos _
  · intro d
    exact (g.series_sub k l d).trans (sub_eq_zero.mpr (h d))

end Grade
end MatchRank

#print axioms MatchRank.Grade.mem
#print axioms MatchRank.Grade.fiber_zero
#print axioms MatchRank.Grade.plus_back
#print axioms MatchRank.Grade.series_cone
#print axioms MatchRank.Grade.from_cones
#print axioms MatchRank.Grade.series_of
#print axioms MatchRank.Grade.series_sub
#print axioms MatchRank.Grade.series_shift
#print axioms MatchRank.Grade.series_one
#print axioms MatchRank.Grade.determine
