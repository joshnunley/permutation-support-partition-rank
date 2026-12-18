import JointDegrees
import Mathlib.Data.Nat.Choose.Sum

/-! Shifting the degree of a finite numerator, then subtracting, loses at
most one of the vanishing moments as long as the shift has nonzero weight. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}

section
variable {A : Type} [AddCommMonoid A] {W : A →+ ℂ} {k : A →₀ ℂ} {n : ℕ}

def moment (W : A →+ ℂ) (k : A →₀ ℂ) (r : ℕ) := test k (fun a => W a ^ r)

def Vanish (W : A →+ ℂ) (k : A →₀ ℂ) (n : ℕ) := ∀ r < n, moment W k r = 0

lemma moment_sub (W : A →+ ℂ) (k l : A →₀ ℂ) (r : ℕ) :
    moment W (k - l) r = moment W k r - moment W l r := test_sub ..

lemma moment_shift (W : A →+ ℂ) (k : A →₀ ℂ) (b : A) (r : ℕ) :
    moment W (k.mapDomain (b + ·)) r =
      ∑ i ∈ range (r + 1), moment W k i * W b ^ (r - i) * (r.choose i : ℂ) := by
  unfold moment
  rw [test_map]
  simp only [test, Finsupp.sum, map_add]
  simp_rw [add_comm (W b), add_pow, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [mul_assoc]

lemma Vanish.shift (hk : Vanish W k n) (b : A) : Vanish W (k.mapDomain (b + ·)) n := by
  intro r hr
  rw [moment_shift]
  apply sum_eq_zero
  intro i hi
  rw [hk i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hr), zero_mul, zero_mul]

lemma Vanish.sub {l : A →₀ ℂ} (hk : Vanish W k n) (hl : Vanish W l n) :
    Vanish W (k - l) n := by
  intro r hr
  rw [moment_sub, hk _ hr, hl _ hr, sub_self]

lemma Vanish.drop {b : A} (h : Vanish W (k - k.mapDomain (b + ·)) n)
    (hb : W b ≠ 0) : Vanish W k (n - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have he := h (r + 1) (by omega)
    rw [moment_sub, moment_shift, sum_range_succ, sum_range_succ] at he
    rw [sum_eq_zero (fun i hi => by
      have hir := mem_range.mp hi
      rw [ih i hir (by omega), zero_mul, zero_mul])] at he
    simp only [zero_add, Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.add_sub_cancel_left, tsub_self, pow_zero, pow_one] at he
    have hz : moment W k r * W b * (↑(r + 1) : ℂ) = 0 := by
      have hh := (sub_eq_zero.mp he).symm
      exact add_right_cancel (hh.trans (zero_add _).symm)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_right hb

end

lemma Grade.transport [IsOrderedAddMonoid D] {k l : Ex V →₀ ℂ} {w : D →+ ℂ} {n : ℕ}
    (he : ∀ d, g.series k d = g.series l d) (h : Vanish (w.comp g.wt) l n) :
    Vanish (w.comp g.wt) k n :=
  fun r hr => (g.determine he (fun d => w d ^ r)).trans (h r hr)

end MatchRank

#print axioms MatchRank.moment_sub
#print axioms MatchRank.moment_shift
#print axioms MatchRank.Vanish.shift
#print axioms MatchRank.Vanish.sub
#print axioms MatchRank.Vanish.drop
#print axioms MatchRank.Grade.transport
