import StarForm

/-! Fix one prescribed match. The remaining table has full permutation support. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

def extendRow (i : I) (j : J) (x : Others i → Others j) (k : I) : J :=
  if h : k ≠ i then (x ⟨k,h⟩).val else j

section
omit [Fintype I] [Fintype J]

@[simp] lemma extend_same (i : I) (j : J) (x : Others i → Others j) : extendRow i j x i = j := by
  simp [extendRow]

lemma extend_other {i k : I} {j : J} (x : Others i → Others j) (h : k ≠ i) :
    extendRow i j x k = (x ⟨k,h⟩).val := dif_pos h

lemma extend_bij {i : I} {j : J} (x : Others i → Others j) :
    Function.Bijective (extendRow i j x) ↔ Function.Bijective x := by
  constructor
  · intro h
    constructor
    · rintro ⟨u,hu⟩ ⟨v,hv⟩ he
      apply Subtype.ext
      apply h.1
      rw [extend_other x hu, extend_other x hv, he]
    · rintro ⟨b,hb⟩
      obtain ⟨k,hk⟩ := h.2 b
      have hki : k ≠ i := fun e => hb (hk.symm.trans (e ▸ extend_same i j x))
      exact ⟨⟨k,hki⟩,Subtype.ext ((extend_other x hki).symm.trans hk)⟩
  · intro h
    constructor
    · intro k l he
      by_cases hk : k = i
      · subst k
        by_contra hl
        rw [extend_same, extend_other x (Ne.symm hl)] at he
        exact (x ⟨l,Ne.symm hl⟩).prop he.symm
      · rw [extend_other x hk] at he
        by_cases hl : l = i
        · subst l
          rw [extend_same] at he
          exact ((x ⟨k,hk⟩).prop he).elim
        · rw [extend_other x hl] at he
          exact congrArg Subtype.val (h.1 (Subtype.ext he))
    · intro b
      by_cases hb : b = j
      · exact ⟨i,(extend_same ..).trans hb.symm⟩
      obtain ⟨⟨k,hk⟩,he⟩ := h.2 ⟨b,hb⟩
      exact ⟨k,(extend_other x hk).trans (congrArg Subtype.val he)⟩

lemma Full.minor (hf : Full f) (i : I) (j : J) :
    Full (fun x => f (extendRow i j x)) :=
  fun x => (hf _).trans (extend_bij x)

end

namespace StarForm
variable (s : StarForm f a)

def leaf (t : Others a) (i : Others t) : Others t.val := ⟨i.val.val, fun e => i.prop (Subtype.ext e)⟩
def center (t : Others a) : Others t.val := ⟨a,t.prop.symm⟩

def minorCut (t : Others a) (j : J) (hn : 3 < Fintype.card I) (i : Others t) :
    Cut K (Others t.val) (Others j) where
  side := {center t,leaf t i}
  l := fun x => s.B i.val (extendRow t.val j x a) (extendRow t.val j x i.val.val)
  r := fun x => s.G i.val (extendRow t.val j x)
  small := insert_nonempty ..
  large := by
    have hc := card_rest ({center t, leaf t i} : Finset (Others t.val))
    have he : center t ≠ leaf t i := fun e => i.val.prop (congrArg Subtype.val e.symm)
    rw [card_pair he, others_card] at hc
    exact card_pos.mp (by omega)
  left := by
    intro x y h
    dsimp only
    have hi : i.val.val ≠ t.val := (leaf t i).prop
    rw [extend_other x t.prop.symm, extend_other y t.prop.symm,
      extend_other x hi, extend_other y hi]
    change s.B i.val (x (center t)).val (x (leaf t i)).val =
      s.B i.val (y (center t)).val (y (leaf t i)).val
    rw [h (center t) (by simp), h (leaf t i) (by simp)]
  right := by
    intro x y h
    apply s.outside
    intro k hka hki
    by_cases hk : k = t.val
    · simp [hk]
    rw [extend_other x hk, extend_other y hk]
    have hm : (⟨k,hk⟩ : Others t.val) ∈ rest {center t,leaf t i} := by
      simp only [mem_rest, mem_insert, mem_singleton, not_or]
      exact ⟨fun e => hka (congrArg Subtype.val e),fun e => hki (congrArg Subtype.val e)⟩
    rw [h _ hm]

omit [Fintype J] in
lemma minor_zero (t : Others a) (j : J) (hn : 3 < Fintype.card I)
    (hz : ∀ u, s.B t u j = 0) (x : Others t.val → Others j) :
    f (extendRow t.val j x) = ∑ i, (s.minorCut t j hn i).value x := by
  rw [s.formula, ← add_sum_erase _ _ (mem_univ t), extend_same, hz, zero_mul, zero_add]
  rw [sum_subtype _ (show ∀ u, u ∈ univ.erase t ↔ u ≠ t by simp)]
  rfl

/-- A zero column would leave only n−2 terms on a full (n−1)-row minor.
For even n the odd-size bound rules this out. -/
theorem column (hf : Full f) (hn : 3 < Fintype.card I) (hev : Even (Fintype.card I))
    (hj : Fintype.card J = Fintype.card I) (t : Others a) (j : J) :
    ∃ u, s.B t u j ≠ 0 := by
  by_contra! hz
  have hl := (hf.minor t.val j).lower _ (s.minor_zero t j hn hz)
    (n := Fintype.card I - 1) (by omega) (others_card _) ((others_card _).trans (by rw [hj]))
  have hc := (others_card t).trans (congrArg (· - 1) (others_card a))
  obtain ⟨k,hk⟩ := hev
  simp only [← Nat.card_eq_fintype_card] at hl hc hk hn
  rcases hl with h | ⟨⟨l,hl⟩,_⟩ <;> omega

end StarForm
end MatchRank

#print axioms MatchRank.extend_same
#print axioms MatchRank.extend_other
#print axioms MatchRank.extend_bij
#print axioms MatchRank.Full.minor
#print axioms MatchRank.StarForm.minor_zero
#print axioms MatchRank.StarForm.column
