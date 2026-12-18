import Moments

/-! From vanishing moments for all pieces killed by f to a lower bound
on the number of products in a homogeneous decomposition. -/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}

variable [IsOrderedAddMonoid D] {u : D} {f : Poly K V} {w : D →+ ℂ} {n : ℕ}

/-- Every subquotient has a finite numerator. If f annihilates it, its
first n moments vanish in the given direction. -/
def Obstruction (g : Grade V D) (f : Poly K V) (u : D) (w : D →+ ℂ) (n : ℕ) :=
  ∀ P : Piece g K, ∃ k : Ex V →₀ ℂ, (∀ d, g.series k d = P.H d) ∧
    (P.Kills u f → Vanish (w.comp g.wt) k n)

variable {T : Type} (b : T → Ex V) (q h : T → Poly K V)

lemma Obstruction.descend (ho : Obstruction g f u w n)
    (t : Finset T) (hq : ∀ i ∈ t, g.Homog (g.wt (b i)) (q i))
    (hh : ∀ i ∈ t, g.Homog (u - g.wt (b i)) (h i))
    (hw : ∀ i ∈ t, w (g.wt (b i)) ≠ 0)
    (P : Piece g K) (kill : P.Kills u (f - ∑ i ∈ t, q i * h i)) :
    ∃ k : Ex V →₀ ℂ, (∀ d, g.series k d = P.H d) ∧ Vanish (w.comp g.wt) k (n - t.card) := by
  induction t using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨k, hk, hv⟩ := ho P
    simp only [sum_empty, sub_zero] at kill
    exact ⟨k, hk, by simpa using hv kill⟩
  | @insert a t ha ih =>
    have hqa := hq a (mem_insert_self ..)
    have hha := hh a (mem_insert_self ..)
    have hwa := hw a (mem_insert_self ..)
    have ht := ih (fun i hi => hq i (mem_insert_of_mem hi))
      (fun i hi => hh i (mem_insert_of_mem hi))
      (fun i hi => hw i (mem_insert_of_mem hi))
    rw [sum_insert ha, add_comm (q a * h a), ← sub_sub] at kill
    have h₁ := (P.plus_old hqa kill).add ((P.plus_kill hqa).mul hha)
    have h₂ := (P.colon_old hqa kill).add ((P.colon_kill hqa).mul hha)
    rw [sub_add_cancel] at h₁ h₂
    obtain ⟨l,hl,vl⟩ := ht _ h₁
    obtain ⟨m,hm,vm⟩ := ht _ h₂
    obtain ⟨k,hk,_⟩ := ho P
    refine ⟨k,hk,?_⟩
    rw [card_insert_of_notMem ha, ← Nat.sub_sub]
    apply Vanish.drop (b := b a) _ hwa
    apply Grade.transport _ (vl.sub (vm.shift (b a)))
    intro d
    rw [Grade.series_sub, Grade.series_sub, Grade.series_shift, Grade.series_shift,
      hk, hk, hl, hm, P.step hqa]

theorem Obstruction.cover (ho : Obstruction g f u w n)
    {L : Type} [LinearOrder L] (o : Ex V → L) (inj : Function.Injective o)
    (t : Finset T) (hq : ∀ i ∈ t, g.Homog (g.wt (b i)) (q i))
    (hh : ∀ i ∈ t, g.Homog (u - g.wt (b i)) (h i))
    (decomp : f = ∑ i ∈ t, q i * h i) (len : t.card < n) :
    ∃ i ∈ t, w (g.wt (b i)) = 0 := by
  by_contra! hn
  have hkill : (Piece.ring g K).Kills u (f - ∑ i ∈ t, q i * h i) := by
    intro d p _
    rw [decomp, sub_self, zero_mul]
    exact Submodule.zero_mem _
  obtain ⟨k,hk,hv⟩ := ho.descend b q h t hq hh hn _ hkill
  have hs (d : D) : g.series (Finsupp.single 0 1) d = g.series k d := by
    rw [hk, g.series_one, Piece.H, Piece.ring, Sheet.dim_empty, sub_zero, Sheet.dim_full o g K inj]
  have hv' := Grade.transport hs hv 0 (Nat.sub_pos_of_lt len)
  simp [moment] at hv'

end MatchRank

#print axioms MatchRank.Obstruction.descend
#print axioms MatchRank.Obstruction.cover
