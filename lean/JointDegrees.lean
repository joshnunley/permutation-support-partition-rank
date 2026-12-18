import PairStep
import Mathlib.Algebra.Order.Monoid.Prod

/-! Independence of the joint numerator from any column-preserving tie-breaker. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}

variable {E : Type} [AddCommGroup E] [PartialOrder E]

def Grade.joint (g : Grade V D) (c : Grade V E) : Grade V (D × E) where
  wt := g.wt.prod c.wt
  pos a := ⟨g.pos a, c.pos a⟩
  nz a e := g.nz a (congrArg Prod.fst e)
  fin b := (g.fin b.1).subset (fun _ h => congrArg Prod.fst h)

lemma Grade.joint_mem {c : Grade V E} {x : Ex V} {b : D × E} :
    x ∈ (g.joint c).fiber b ↔ g.wt x = b.1 ∧ c.wt x = b.2 := by
  rw [Grade.mem]
  exact Prod.ext_iff

variable {C L : Type} [LinearOrder C] [LinearOrder L]

namespace Sheet

def jointDim (M : Sheet g K) (c : Grade V E) (r : E → C) (b : D × E) : ℂ :=
  ((finrank K (restricted (M.part b.1) (fun x => r (c.wt x) ≤ r b.2)) -
    finrank K (restricted (M.part b.1) (fun x => r (c.wt x) < r b.2)) : ℕ) : ℂ)

lemma joint_series {c : Grade V E} {r : E → C} (hr : Function.Injective r)
    (M : Sheet g K) {o : Ex V → L} (ho : Function.Injective o)
    (hc : ∀ x y, o x ≤ o y → r (c.wt x) ≤ r (c.wt y))
    {k : Ex V →₀ ℂ} (hk : ∀ x, test k (cone x) = bit (M.init o x)) (b : D × E) :
    (g.joint c).series k b = M.jointDim c r b := by
  rw [Grade.series_of _ _ _ hk, jointDim,
    ← column_count o ho _ _ (M.upper b.1) (fun x => r (c.wt x)) hc (r b.2)]
  apply congrArg (fun s : Finset (Ex V) => (s.card : ℂ))
  ext x
  simp only [mem_filter, Grade.joint_mem]
  simp only [Grade.mem, init, hr.eq_iff]
  by_cases e : g.wt x = b.1
  · simp [e, and_comm]
  · simp [e]

end Sheet

namespace Piece

variable [Finite V] [AddCommMonoid L] [IsOrderedCancelAddMonoid L]

def jointDim (P : Piece g K) (c : Grade V E) (r : E → C) (b : D × E) : ℂ :=
  P.J.jointDim c r b - P.I.jointDim c r b

lemma common {c : Grade V E} {r : E → C} (hr : Function.Injective r)
    (P : Piece g K) {o : Ex V →+ L} (ho : Function.Injective o)
    (hc : ∀ x y, o x ≤ o y → r (c.wt x) ≤ r (c.wt y)) :
    ∃ k : Ex V →₀ ℂ, (∀ d, g.series k d = P.H d) ∧
      (∀ b, (g.joint c).series k b = P.jointDim c r b) ∧
      ∀ (u : D) (f : Poly K V) (w : Ex V), P.Kills u f → Leads o f w →
        ∀ φ : Ex V → ℂ, (∀ a, φ (away w a) = φ a) → test k φ = 0 := by
  obtain ⟨k, hk⟩ := numerator _ (P.J.upward o ho)
  obtain ⟨l, hl⟩ := numerator _ (P.I.upward o ho)
  refine ⟨k - l, ?_, ?_, ?_⟩
  · intro d
    rw [Grade.series_sub, P.J.series o ho hk, P.I.series o ho hl]
    rfl
  · intro b
    rw [Grade.series_sub, P.J.joint_series hr ho hc hk, P.I.joint_series hr ho hc hl]
    rfl
  · intro u f w hkill hlead φ hφ
    apply suppress hk hl _ _ φ hφ
    · rintro x ⟨p,hp,hx⟩
      exact ⟨p, P.sub _ hp, hx⟩
    · rintro x ⟨p,hp,hx⟩
      have e := hkill _ _ hp
      have le := hx.mul ho hlead
      rw [mul_comm] at le
      have hd := P.I.degree _ _ e _ le.1
      exact ⟨_, hd.symm ▸ e, le⟩

end Piece
end MatchRank

#print axioms MatchRank.Grade.joint_mem
#print axioms MatchRank.Sheet.joint_series
#print axioms MatchRank.Piece.common
