import TopProduct

/-!
Take leading positions by comparing the column degrees first.
Changing the tie-breaker preserves their number at every column degree.
-/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank

variable {K V C L : Type} [Field K] [LinearOrder C] [LinearOrder L]

def restricted (M : Submodule K (Poly K V)) (P : Ex V → Prop) : Submodule K (Poly K V) where
  carrier := {p | p ∈ M ∧ ∀ x, p.coeff x ≠ 0 → P x}
  zero_mem' := ⟨M.zero_mem, fun x h => (h rfl).elim⟩
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨M.add_mem hp hq, fun x hx => ?_⟩
    by_cases h : p.coeff x = 0
    · exact hq' _ (fun e => hx (by simp [h, e]))
    · exact hp' _ h
  smul_mem' := by
    rintro r p ⟨hp, hp'⟩
    exact ⟨M.smul_mem r hp, fun x hx => hp' x (fun e => hx (by simp [e]))⟩

variable (o : Ex V → L) (ho : Function.Injective o)
  (M : Submodule K (Poly K V)) (s : Finset (Ex V))
  (hs : ∀ p ∈ M, ∀ x, p.coeff x ≠ 0 → x ∈ s)
include ho hs

lemma cut_count (P : Ex V → Prop) (hP : ∀ x y, o x ≤ o y → P y → P x) :
    finrank K (restricted M P) = (s.filter fun x => Pivot o M x ∧ P x).card := by
  rw [(pivot_count o ho (restricted M P) s (fun p hp => hs p hp.1)).2]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨p,hp,hx⟩
    exact ⟨⟨p,hp.1,hx⟩, hp.2 x hx.1⟩
  · rintro ⟨⟨p,hp,hx⟩,h⟩
    exact ⟨p, ⟨hp, fun y hy => hP y x (hx.2 y hy) h⟩, hx⟩

lemma column_count (c : Ex V → C) (hc : ∀ x y, o x ≤ o y → c x ≤ c y) (b : C) :
    (s.filter fun x => Pivot o M x ∧ c x = b).card =
    finrank K (restricted M (fun x => c x ≤ b)) - finrank K (restricted M (fun x => c x < b)) := by
  rw [cut_count o ho M s hs _ (fun x y e h => le_trans (hc x y e) h),
      cut_count o ho M s hs _ (fun x y e h => lt_of_le_of_lt (hc x y e) h)]
  let t := s.filter fun x => Pivot o M x ∧ c x ≤ b
  have h1 : (t.filter fun x => c x < b) = s.filter fun x => Pivot o M x ∧ c x < b := by
    ext x
    simp only [t, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1,h.2.2.le⟩,h.2.2⟩⟩
  have h2 : (t.filter fun x => ¬ c x < b) = s.filter fun x => Pivot o M x ∧ c x = b := by
    ext x
    simp only [t, mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,le_antisymm h.1.2.2 h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.le⟩,h.2.2.ge⟩⟩
  have e := card_filter_add_card_filter_not (s := t) (fun x => c x < b)
  rw [h1, h2] at e
  convert (Nat.sub_eq_of_eq_add' e.symm).symm using 1
  congr 2
  all_goals
    ext x
    simp only [t, mem_filter]

end MatchRank

#print axioms MatchRank.cut_count
#print axioms MatchRank.column_count
