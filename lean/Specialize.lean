import Obstruction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Interpolate the column contribution away, using only univariate polynomials. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}


open Polynomial in
lemma interpolate {A : Type} (k : A →₀ ℂ) (s t : A → ℂ) (Z : Finset ℂ)
    (r : ℕ) (hr : r < Z.card)
    (hz : ∀ z ∈ Z, test k (fun a => (s a - z * t a)^r) = 0) :
    test k (fun a => (s a)^r) = 0 := by
  let p : ℂ[X] := ∑ a ∈ k.support, C (k a) * (C (s a) - X * C (t a))^r
  have ev (z : ℂ) : p.eval z = test k (fun a => (s a - z * t a)^r) := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, test, Finsupp.sum]
  have deg : p.natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro a _
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have e : (C (s a) - X * C (t a)).natDegree ≤ 1 :=
      natDegree_sub_le .. |>.trans (max_le (by simp)
        ((natDegree_mul_C_le _ _).trans natDegree_X_le))
    simpa using Nat.mul_le_mul_left r e
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p Z
    (fun z h => (ev z).trans (hz z h)) (lt_of_le_of_lt deg hr)
  simpa [hp] using (ev 0).symm

variable {E : Type} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Finite V] [IsOrderedAddMonoid D]
  {B L : Type} [LinearOrder B] [LinearOrder L] [AddCommMonoid L] [IsOrderedCancelAddMonoid L]

/-- A sufficient condition for a moment obstruction. At each of the specified
scalars, some leading monomial only involves variables whose two weights agree. -/
theorem from_leaders {c : Grade V E} {r : E → B} (hr : Function.Injective r)
    (f : Poly K V) (u : D) (w : D →+ ℂ) (v : E →+ ℂ) (Z : Finset ℂ) (hne : Z.Nonempty)
    (leaders : ∀ z ∈ Z, ∃ o : Ex V →+ L, Function.Injective o ∧
      (∀ x y, o x ≤ o y → r (c.wt x) ≤ r (c.wt y)) ∧
      ∃ a, Leads o f a ∧ ∀ x, w (g.wt (away a x)) - z * v (c.wt (away a x)) =
        w (g.wt x) - z * v (c.wt x)) :
    Obstruction g f u w Z.card := by
  intro P
  obtain ⟨z₀,h₀⟩ := hne
  obtain ⟨o,hi,hc,_⟩ := leaders z₀ h₀
  obtain ⟨k,hk,hjoint,_⟩ := P.common hr hi hc
  refine ⟨k,hk,?_⟩
  intro hkill m hm
  apply interpolate k (fun x => w (g.wt x)) (fun x => v (c.wt x)) Z m hm
  intro z hz
  obtain ⟨o',hi',hc',a,hl,ha⟩ := leaders z hz
  obtain ⟨l,_,hl',hs⟩ := P.common hr hi' hc'
  have ee := (g.joint c).determine (k := k) (l := l)
    (fun b => (hjoint b).trans (hl' b).symm) (fun b => (w b.1 - z * v b.2)^m)
  exact ee.trans (hs u f a hkill hl (fun x => (w (g.wt x) - z * v (c.wt x))^m)
    (fun x => congrArg (· ^ m) (ha x)))

end MatchRank

#print axioms MatchRank.interpolate
#print axioms MatchRank.from_leaders
