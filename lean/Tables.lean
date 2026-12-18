import Classification

/-! Replace the invariance formulation of a cut by functions taking only
their own coordinates as arguments. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

omit [Fintype I] [Fintype J] [Field K] in
lemma Reads.factor [Nonempty J] {S : Finset I} (h : Reads S f) :
    ∃ g : (S → J) → K, ∀ x, f x = g (fun i => x i.val) := by
  let e (x : S → J) (i : I) := if h : i ∈ S then x ⟨i,h⟩ else Classical.arbitrary J
  exact ⟨fun x => f (e x), fun x => h _ _ (fun i hi => by simp [e, hi])⟩

omit [Fintype J] [Field K] in
lemma Reads.rightFactor [Nonempty J] {S : Finset I} (h : Reads (rest S) f) :
    ∃ g : ({i : I // i ∉ S} → J) → K, ∀ x, f x = g (fun i => x i.val) := by
  let e (x : {i : I // i ∉ S} → J) (i : I) :=
    if h : i ∉ S then x ⟨i,h⟩ else Classical.arbitrary J
  exact ⟨fun x => f (e x), fun x => h _ _ (fun i hi => by simp [e, mem_rest.mp hi])⟩

omit [Fintype J] in
theorem length_iff [Nonempty J] (m : ℕ) : HasLength f m ↔
    ∃ (S : Fin m → Finset I)
      (L : ∀ t, (↥(S t) → J) → K)
      (R : ∀ t, ({i : I // i ∉ S t} → J) → K),
      (∀ t, 0 < (S t).card ∧ (S t).card < Fintype.card I) ∧
      ∀ x : I → J, f x = ∑ t, L t (fun i => x i.val) * R t (fun i => x i.val) := by
  constructor
  · rintro ⟨b,hb⟩
    choose L hL using fun t => (b t).left.factor
    choose R hR using fun t => (b t).right.rightFactor
    refine ⟨fun t => (b t).side,L,R,?_,?_⟩
    · intro t
      have h := card_rest (b t).side
      have hh := card_pos.mpr (b t).large
      exact ⟨card_pos.mpr (b t).small, (Nat.lt_add_of_pos_right hh).trans_eq h⟩
    · intro x
      simp only [hb, Cut.value, hL, hR]
  · rintro ⟨S,L,R,hs,h⟩
    let b (t : Fin m) : Cut K I J := {
      side := S t
      l x := L t (fun i => x i.val)
      r x := R t (fun i => x i.val)
      small := card_pos.mp (hs t).1
      large := card_pos.mp (by have := (hs t).2; have h' := card_rest (S t); omega)
      left := fun x y he => congrArg (L t) (funext fun i => he i.val i.prop)
      right := fun x y he => congrArg (R t) (funext fun i => he i.val (mem_rest.mpr i.prop))
    }
    exact ⟨b,h⟩

omit [Fintype J] in
lemma Exact.least [Nonempty J] {n : ℕ} (h : Exact f n) :
    IsLeast {m | ∃ (S : Fin m → Finset I)
      (L : ∀ t, (↥(S t) → J) → K)
      (R : ∀ t, ({i : I // i ∉ S t} → J) → K),
      (∀ t, 0 < (S t).card ∧ (S t).card < Fintype.card I) ∧
      ∀ x : I → J, f x = ∑ t, L t (fun i => x i.val) * R t (fun i => x i.val)} n :=
  ⟨(length_iff _).mp h.1, fun i hi => h.2 _ ((length_iff i).mpr hi)⟩

end MatchRank

#print axioms MatchRank.Reads.factor
#print axioms MatchRank.Reads.rightFactor
#print axioms MatchRank.length_iff
#print axioms MatchRank.Exact.least
