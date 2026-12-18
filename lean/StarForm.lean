import Hub

/-! A short decomposition must be a sum over the leaves of a star.
Each term is a bilinear form on the hub and one leaf, times a function
of all other rows. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

abbrev Others {I : Type} (a : I) := {x : I // x ≠ a}

lemma others_card (a : I) : Fintype.card (Others a) = Fintype.card I - 1 := by
  unfold Others
  rw [Fintype.card_subtype_compl (fun x => x = a)]
  simp

structure StarForm (f : Tensor K I J) (a : I) where
  B : Others a → J → J → K
  G : Others a → Tensor K I J
  outside : ∀ t x y, (∀ i, i ≠ a → i ≠ t.val → x i = y i) → G t x = G t y
  formula : ∀ x, f x = ∑ t, B t (x a) (x t.val) * G t x

def Cut.flip (b : Cut K I J) : Cut K I J where
  side := rest b.side
  l := b.r
  r := b.l
  small := b.large
  large := by rw [rest_rest]; exact b.small
  left := b.right
  right := by rw [rest_rest]; exact b.left

omit [Fintype J] in
lemma Cut.orient (b : Cut K I J) (S : Finset I)
    (h : pairSide b.side = S ∨ rest (pairSide b.side) = S) :
    ∃ c : Cut K I J, c.side = S ∧ ∀ x, c.value x = b.value x := by
  have he : b.side = S ∨ rest b.side = S := by
    unfold pairSide at h
    split at h
    · exact h
    · rw [rest_rest] at h
      exact h.symm
  rcases he with he|he
  · exact ⟨b, he, fun _ => rfl⟩
  · exact ⟨b.flip, he, fun x => mul_comm ..⟩

variable {T : Type} [Fintype T] {f : Tensor K I J}

omit [Fintype J] in
lemma star_of_hub (a : I) (p : T ≃ Others a) (b : T → Cut K I J)
    (he : ∀ x, f x = ∑ i, (b i).value x)
    (hp : ∀ i, pairSide (b i).side = {a,(p i).val} ∨
      rest (pairSide (b i).side) = {a,(p i).val}) :
    Nonempty (StarForm f a) := by
  choose c hc hv using fun i => (b i).orient _ (hp i)
  refine ⟨⟨fun t u v => (c (p.symm t)).l (fun i => if i = a then u else v),
    fun t => (c (p.symm t)).r, ?_, ?_⟩⟩
  · intro t x y h
    apply (c (p.symm t)).right
    intro i hi
    rw [hc, p.apply_symm_apply] at hi
    simp only [mem_rest, mem_insert, mem_singleton, not_or] at hi
    exact h _ hi.1 hi.2
  · intro x
    rw [he]
    apply Fintype.sum_equiv p
    intro i
    simp only [p.symm_apply_apply, ← hv]
    unfold Cut.value
    apply congrArg (· * (c i).r x)
    apply (c i).left
    intro j hj
    rw [hc] at hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl|rfl
    · simp
    · simp [(p i).prop]

theorem Full.star (hf : Full f) (b : T → Cut K I J)
    (he : ∀ x, f x = ∑ i, (b i).value x)
    {n : ℕ} (hn : 2 < n) (hi : Fintype.card I = n) (hj : Fintype.card J = n)
    (ht : Fintype.card T < n) :
    Even n ∧ Fintype.card T = n - 1 ∧ ∃ a, Nonempty (StarForm f a) := by
  have : NeZero n := ⟨by omega⟩
  have h := hf.tight b he (by omega) hi hj ht
  obtain ⟨a,p,hp⟩ := h.hub hn hi
  exact ⟨h.even (by omega),h.length,a,star_of_hub a p b he hp⟩

theorem Full.lower (hf : Full f) (b : T → Cut K I J)
    (he : ∀ x, f x = ∑ i, (b i).value x)
    {n : ℕ} (hn : 1 < n) (hi : Fintype.card I = n) (hj : Fintype.card J = n) :
    n ≤ Fintype.card T ∨ (Even n ∧ Fintype.card T = n - 1) := by
  rcases le_or_gt n (Fintype.card T) with h|h
  · exact Or.inl h
  have : NeZero n := ⟨by omega⟩
  have ht := hf.tight b he hn hi hj h
  exact Or.inr ⟨ht.even hn, ht.length⟩

end MatchRank

#print axioms MatchRank.others_card
#print axioms MatchRank.Cut.orient
#print axioms MatchRank.star_of_hub
#print axioms MatchRank.Full.star
#print axioms MatchRank.Full.lower
