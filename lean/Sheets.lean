import ColumnCount

/-! Homogeneous pieces of ideals. All dimensions are finite at fixed degree. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}

def Grade.Homog (g : Grade V D) (d : D) (p : Poly K V) : Prop :=
  ∀ x, p.coeff x ≠ 0 → g.wt x = d

lemma Grade.Homog.mul {d e : D} {p q : Poly K V} (hp : g.Homog d p) (hq : g.Homog e q) :
    g.Homog (d + e) (p * q) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := factor_coeff hx
  rw [map_add, hp _ ha, hq _ hb]

lemma Grade.hmono (g : Grade V D) (x : Ex V) : g.Homog (g.wt x) (mono K x) :=
  fun _ e => congrArg _ (mono_ne.mp e).symm

structure Sheet (g : Grade V D) (K : Type) [Field K] where
  part : D → Submodule K (Poly K V)
  degree : ∀ d p, p ∈ part d → g.Homog d p
  stable : ∀ {d e : D} {p q : Poly K V}, p ∈ part d → g.Homog e q → q * p ∈ part (e + d)

namespace Sheet

def full (g : Grade V D) (K : Type) [Field K] : Sheet g K where
  part d := restricted ⊤ (fun x => g.wt x = d)
  degree _ _ h := h.2
  stable hp hq := ⟨Submodule.mem_top, hq.mul hp.2⟩

def empty (g : Grade V D) (K : Type) [Field K] : Sheet g K where
  part _ := ⊥
  degree _ _ h := by
    simp only [Submodule.mem_bot] at h
    rw [h]
    exact fun x he => (he rfl).elim
  stable hp _ := by simp only [Submodule.mem_bot] at hp ⊢; rw [hp, mul_zero]

variable (M : Sheet g K)

lemma upper (d : D) : ∀ p ∈ M.part d, ∀ x, p.coeff x ≠ 0 → x ∈ g.fiber d :=
  fun p h x e => g.mem.mpr (M.degree d p h x e)

instance finite (d : D) : FiniteDimensional K (M.part d) := by
  let f : M.part d →ₗ[K] (g.fiber d → K) := LinearMap.pi (fun i => readOut _ i.val)
  apply FiniteDimensional.of_injective f
  apply (injective_iff_map_eq_zero f).mpr
  intro p hp
  apply Subtype.ext
  change p.val = 0
  apply AddMonoidAlgebra.coeff_eq_zero.mp
  apply Finsupp.ext
  intro x
  change p.val.coeff x = 0
  by_contra hn
  exact hn (congrFun hp ⟨x, M.upper _ _ p.prop _ hn⟩)

def dim (d : D) : ℂ := finrank K (M.part d)

variable {L : Type} [LinearOrder L] (o : Ex V → L)
def init (x : Ex V) := Pivot o (M.part (g.wt x)) x

lemma series {k : Ex V →₀ ℂ} (ho : Function.Injective o)
    (hk : ∀ x, test k (cone x) = bit (M.init o x)) (d : D) :
    g.series k d = M.dim d := by
  rw [g.series_of _ _ hk, dim, (pivot_count o ho _ _ (M.upper d)).2]
  apply congrArg (fun t : Finset (Ex V) => (t.card : ℂ))
  ext x
  simp only [mem_filter, Grade.mem, init]
  exact and_congr_right fun e => by rw [e]

lemma dim_full (g : Grade V D) (K : Type) [Field K] (ho : Function.Injective o) (d : D) :
    (full g K).dim d = ((g.fiber d).card : ℂ) := by
  rw [dim, (pivot_count o ho _ _ ((full g K).upper d)).2]
  have hp (x : Ex V) (hx : x ∈ g.fiber d) :
      Pivot o ((full g K).part d) x :=
    ⟨mono K x, ⟨Submodule.mem_top, (g.mem.mp hx) ▸ g.hmono x⟩, mono_leads ..⟩
  rw [filter_true_of_mem hp]

@[simp] lemma dim_empty (g : Grade V D) (K : Type) [Field K] (d : D) :
    (empty g K).dim d = 0 := by
  change (finrank K (⊥ : Submodule K (Poly K V)) : ℂ) = 0
  rw [finrank_bot, Nat.cast_zero]

variable [AddCommMonoid L] [IsOrderedCancelAddMonoid L]

lemma upward (o : Ex V →+ L) (ho : Function.Injective o) (x y : Ex V)
    (hxy : x ≤ y) (hx : M.init o x) : M.init o y := by
  obtain ⟨p,hp,hl⟩ := hx
  have e := Grade.plus_back hxy
  have hq := M.stable hp (g.hmono (y - x))
  rw [← map_add, e] at hq
  have he := (mono_leads o (y - x)).mul ho hl
  rw [e] at he
  exact ⟨_,hq,he⟩

end Sheet
end MatchRank

#print axioms MatchRank.Grade.Homog.mul
#print axioms MatchRank.Grade.hmono
#print axioms MatchRank.Sheet.upper
#print axioms MatchRank.Sheet.series
#print axioms MatchRank.Sheet.dim_full
#print axioms MatchRank.Sheet.dim_empty
#print axioms MatchRank.Sheet.upward
