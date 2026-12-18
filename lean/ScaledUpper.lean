import PairedColumns

/-! Even-size constructions and preservation by diagonal changes of coordinates. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

def StarForm.cut (s : StarForm f a) (hn : 2 < Fintype.card I) (t : Others a) : Cut K I J where
  side := {a,t.val}
  l := fun x => s.B t (x a) (x t.val)
  r := s.G t
  small := insert_nonempty ..
  large := by
    have he := card_rest ({a,t.val} : Finset I)
    rw [card_pair t.prop.symm] at he
    exact card_pos.mp (by omega)
  left := by
    intro x y h
    simp only [h a (by simp), h t.val (by simp)]
  right := by
    intro x y h
    exact s.outside t _ _ (fun i hi hj => h _ (by simp [hi,hj]))

omit [Fintype J] in
lemma StarForm.length (s : StarForm f a) (hn : 2 < Fintype.card I) :
    HasLength f (Fintype.card I - 1) :=
  length_of_sum (others_card a) (s.cut hn) s.formula

theorem det_upper (K : Type) [Field K] (e : I ≃ J) (hn : 2 < Fintype.card I)
    (hev : Even (Fintype.card I)) : HasLength (detTable K e) (Fintype.card I - 1) := by
  obtain ⟨k,hk⟩ := hev
  have hc : Fintype.card (Fin k × Bool) = Fintype.card J := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hk]
    omega
  let p := Fintype.equivOfCardEq hc
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  let s : StarForm (detTable K e) a :=
    ⟨fun _ => Pairing.B p K,Pairing.G p K e a,Pairing.outside p K e a,Pairing.formula p K e a⟩
  exact s.length hn

def Cut.scale (w : I → J → K) (c : Cut K I J) : Cut K I J where
  side := c.side
  l := fun x => c.l x * ∏ i ∈ c.side, w i (x i)
  r := fun x => c.r x * ∏ i ∈ rest c.side, w i (x i)
  small := c.small
  large := c.large
  left _ _ h := congrArg₂ (· * ·) (c.left _ _ h)
    (prod_congr rfl fun i hi => congrArg (w i) (h i hi))
  right _ _ h := congrArg₂ (· * ·) (c.right _ _ h)
    (prod_congr rfl fun i hi => congrArg (w i) (h i hi))

omit [Fintype J] in
lemma Cut.scale_value (w : I → J → K) (c : Cut K I J) (x : I → J) :
    (c.scale w).value x = c.value x * ∏ i, w i (x i) := by
  simp only [value, scale, rest]
  rw [mul_mul_mul_comm, prod_mul_prod_compl]

omit [Fintype J] in
theorem HasLength.scale {m : ℕ} (h : HasLength f m) (w : I → J → K) :
    HasLength (fun x => f x * ∏ i, w i (x i)) m := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun i => (b i).scale w, fun x => ?_⟩
  simp only [Cut.scale_value, hb, sum_mul]

lemma ScaledDet.upper {e : I ≃ J} (h : ScaledDet e f)
    (hn : 2 < Fintype.card I) (hev : Even (Fintype.card I)) :
    HasLength f (Fintype.card I - 1) := by
  obtain ⟨w,_,hw⟩ := h
  rw [show f = _ from funext hw]
  exact (det_upper K e hn hev).scale w

end MatchRank

#print axioms MatchRank.StarForm.length
#print axioms MatchRank.det_upper
#print axioms MatchRank.Cut.scale_value
#print axioms MatchRank.HasLength.scale
#print axioms MatchRank.ScaledDet.upper
