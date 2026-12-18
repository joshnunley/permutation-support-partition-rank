import PairEdges

/-! Rigidity of the partitions. For n > 4 there is a common vertex.
For n = 4 choose either side of each split to get the same conclusion. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

variable {T : Type} [Fintype T] {E : T → Finset I}

omit [Fintype I] in
lemma pair_eq {S : Finset I} {a b : I} (hc : S.card = 2)
    (ha : a ∈ S) (hb : b ∈ S) (hn : a ≠ b) : S = {a,b} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by rw [hc, card_pair hn])
  simp [insert_subset_iff, ha, hb]

namespace Tight
variable (h : Tight n E)
include h

omit [NeZero n] [Fintype I] in
lemma through (hn : 1 < n) (a : I) (j : T) (hj : a ∉ E j) :
    #{i | a ∈ E i} ≤ 2 := by
  choose f hf hg using fun i => h.meet hn i j
  let s := univ.filter fun i => a ∈ E i
  have inj : Set.InjOn f (s : Set T) := by
    intro i hi k hk he
    have hne : ∀ i, a ≠ f i := fun i e => hj (e.symm ▸ hg i)
    apply h.injective
    rw [pair_eq (h.pair i) (mem_filter.mp hi).2 (hf i) (hne i),
        pair_eq (h.pair k) (mem_filter.mp hk).2 (hf k) (hne k), he]
  have hs : s.image f ⊆ E j := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hg i
  have hc := card_le_card hs
  rwa [card_image_of_injOn inj, h.pair] at hc

omit [NeZero n] [Fintype I] in
lemma common (hn : 5 < n) : ∃ a, ∀ t, a ∈ E t := by
  by_contra! hbad
  have hle := h.length
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp (h.pair i)
  obtain ⟨j,hj⟩ := hbad a
  obtain ⟨k,hk⟩ := hbad b
  let s (x : I) := univ.filter fun t => x ∈ E t
  have hu : univ ⊆ s a ∪ s b := by
    intro t _
    obtain ⟨x,hx,ht⟩ := h.meet (by omega) i t
    rw [he] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [s, ht]
  have hcard := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.through (by omega) a j hj) (h.through (by omega) b k hk)))
  rw [card_univ] at hcard
  omega

omit [NeZero n] in
lemma orient (hn : 2 < n) (hc : Fintype.card I = n) :
    ∃ a, ∀ t, ∃ x : {x : I // x ≠ a}, E t = {a,x.val} ∨ rest (E t) = {a,x.val} := by
  have hpos : 0 < Fintype.card I := by omega
  have hx : ∃ a : I, ∀ t, ∃ S, (S = E t ∨ S = rest (E t)) ∧ S.card = 2 ∧ a ∈ S := by
    by_cases hbig : 5 < n
    · obtain ⟨a,ha⟩ := h.common hbig
      exact ⟨a,fun t => ⟨_,Or.inl rfl,h.pair t,ha t⟩⟩
    · obtain ⟨k,hk⟩ := h.even (by omega)
      have hn4 : n = 4 := by omega
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
      refine ⟨a,fun t => ?_⟩
      by_cases ha : a ∈ E t
      · exact ⟨_,Or.inl rfl,h.pair t,ha⟩
      · have hcard := card_rest (E t)
        rw [h.pair t,hc,hn4] at hcard
        exact ⟨_,Or.inr rfl,by omega,mem_rest.mpr ha⟩
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,fun t => ?_⟩
  obtain ⟨S,hS,hc,hm⟩ := ha t
  obtain ⟨x,hx⟩ := (card_pos (s := S.erase a)).mp (by have hh := card_erase_add_one hm; omega)
  obtain ⟨hne, hxm⟩ := mem_erase.mp hx
  refine ⟨⟨x,hne⟩,?_⟩
  have e := pair_eq hc hm hxm hne.symm
  exact hS.imp (fun h => h.symm.trans e) (fun h => h.symm.trans e)

omit [NeZero n] in
lemma hub (hn : 2 < n) (hc : Fintype.card I = n) :
    ∃ a, ∃ p : T ≃ {x : I // x ≠ a}, ∀ t,
      E t = {a,(p t).val} ∨ rest (E t) = {a,(p t).val} := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,ha⟩ := h.orient hn hc
  choose p hp using ha
  have hinj : Function.Injective p := by
    intro i j hij
    obtain ⟨e,he⟩ := h.hit i
    apply h.unique i j e he
    have hiff (t : T) : Balanced (E t) e ↔ Balanced {a,(p t).val} e := by
      rcases hp t with h'|h'
      · rw [h']
      · rw [← h']
        exact (balanced_rest (by omega)).symm
    rwa [hiff i, hij, ← hiff j] at he
  have hcard : Fintype.card T = Fintype.card {x : I // x ≠ a} := by
    rw [h.length, Fintype.card_subtype_compl (fun x => x = a), hc]
    simp
  exact ⟨a,Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hcard⟩),hp⟩

end Tight
end MatchRank

#print axioms MatchRank.pair_eq
#print axioms MatchRank.Tight.through
#print axioms MatchRank.Tight.common
#print axioms MatchRank.Tight.orient
#print axioms MatchRank.Tight.hub
