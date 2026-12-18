import SharpCover

/-! Every covering by at most n−1 proper cuts is tight. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {n : ℕ} [NeZero n] {I : Type} [Fintype I]

variable {T : Type} [Fintype T]

def pairSide (S : Finset I) := if S.card = 2 then S else rest S

lemma balanced_side (hn : 1 < n) {e : I ≃ Mu n} {S : Finset I} :
    Balanced (pairSide S) e ↔ Balanced S e := by
  unfold pairSide
  split
  · rfl
  · exact balanced_rest hn

structure Tight (n : ℕ) (E : T → Finset I) : Prop where
  length : Fintype.card T = n - 1
  pair : ∀ i, (E i).card = 2
  hit : ∀ i, ∃ e : I ≃ Mu n, Balanced (E i) e
  unique : ∀ i j (e : I ≃ Mu n), Balanced (E i) e → Balanced (E j) e → i = j

lemma sharp (S : T → Finset I) (hn : 1 < n) (hc : Fintype.card I = n)
    (ht : Fintype.card T < n) (hs : ∀ i, (S i).Nonempty)
    (hr : ∀ i, (rest (S i)).Nonempty)
    (h : ∀ e : I ≃ Mu n, ∃ i, Balanced (S i) e) : Tight n (pairSide ∘ S) := by
  have hpos : 0 < Fintype.card (I ≃ Mu n) := Fintype.card_pos_iff.mpr
    ⟨Fintype.equivOfCardEq (hc.trans (mu_card n).symm)⟩
  have hc' (e : I ≃ Mu n) : ∃ i ∈ (univ : Finset T), e ∈ good n (S i) := by
    obtain ⟨i,hi⟩ := h e
    exact ⟨i,mem_univ _,mem_good.mpr hi⟩
  have hb (i : T) (_ : i ∈ univ) :
      (n - 1) * (good n (S i)).card ≤ Fintype.card (I ≃ Mu n) := by
    rcases (good n (S i)).eq_empty_or_nonempty with h' | h'
    · simp [h']
    · exact (cap hn hc _ (hs i) (hr i) h').1
  obtain ⟨hle,heq,hu⟩ := cover_count univ (fun i => good n (S i)) (n - 1) hpos
    (by rw [card_univ]; omega) hc' hb
  have hp (i : T) : (good n (S i)).Nonempty := by
    have e := heq i (mem_univ _)
    apply card_pos.mp
    exact Nat.pos_of_mul_pos_left (e.symm ▸ hpos)
  refine ⟨by simpa using hle, ?_, ?_, ?_⟩
  · intro i
    obtain h₁|h₁ := (cap hn hc _ (hs i) (hr i) (hp i)).2 (heq i (mem_univ _))
    · simp [pairSide, h₁]
    · simp only [Function.comp_apply, pairSide]
      split <;> assumption
  · intro i
    obtain ⟨e,he⟩ := hp i
    exact ⟨e, (balanced_side hn).mpr (mem_good.mp he)⟩
  · intro i j e hi hj
    apply card_le_one.mp (hu e).le i _ j
    · simpa only [mem_filter, mem_univ, true_and, mem_good] using (balanced_side hn).mp hj
    · simpa only [mem_filter, mem_univ, true_and, mem_good] using (balanced_side hn).mp hi

section
variable {K J : Type} [Field K] [Fintype J] {f : Tensor K I J}

theorem Full.tight (hf : Full f) (b : T → Cut K I J)
    (he : ∀ x, f x = ∑ i, (b i).value x)
    (hn : 1 < n) (hi : Fintype.card I = n) (hj : Fintype.card J = n)
    (ht : Fintype.card T < n) : Tight n (fun i => pairSide (b i).side) := by
  apply sharp (fun i => (b i).side) hn hi ht (fun i => (b i).small) (fun i => (b i).large)
  intro e
  obtain ⟨i,_,h⟩ := hf.cover univ b he (by simpa using ht) e
    (Fintype.equivOfCardEq (hj.trans (mu_card n).symm))
  exact ⟨i,h⟩

end

omit [NeZero n] [Fintype I] in
lemma Balanced.even {S : Finset I} {e : I ≃ Mu n} (h : Balanced S e) (hc : S.card = 2) :
    Even n := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  have h' : root (e i) + root (e j) = 0 := by simpa [Balanced,hij] using h
  have hp (x : Mu n) : root x ^ n = 1 := (mem_rootsOfUnity' ..).mp x.prop
  by_contra hn
  have he := hp (e i)
  rw [eq_neg_of_add_eq_zero_left h', (Nat.not_even_iff_odd.mp hn).neg_pow, hp] at he
  norm_num at he

omit [NeZero n] [Fintype I] in
lemma Tight.even {E : T → Finset I} (h : Tight n E) (hn : 1 < n) : Even n := by
  have hpos := h.length
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  obtain ⟨_,he⟩ := h.hit i
  exact he.even (h.pair i)

end MatchRank

#print axioms MatchRank.balanced_side
#print axioms MatchRank.sharp
#print axioms MatchRank.Full.tight
#print axioms MatchRank.Balanced.even
#print axioms MatchRank.Tight.even
