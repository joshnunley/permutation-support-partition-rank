import RootCover

/-! Ordinary partition rank of an array. A term is a product of two tables,
each constant on changes outside its part of the partition. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

abbrev Tensor (K I J : Type) := (I → J) → K

def Full (f : Tensor K I J) := ∀ x, f x ≠ 0 ↔ Function.Bijective x

def rest (S : Finset I) := Sᶜ

@[simp] lemma mem_rest {S : Finset I} {i : I} : i ∈ rest S ↔ i ∉ S := mem_compl

@[simp] lemma rest_rest (S : Finset I) : rest (rest S) = S := compl_compl S

lemma card_rest (S : Finset I) : S.card + (rest S).card = Fintype.card I :=
  card_add_card_compl _

def Reads (S : Finset I) (f : Tensor K I J) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

structure Cut (K I J : Type) [Fintype I] where
  side : Finset I
  l : Tensor K I J
  r : Tensor K I J
  small : side.Nonempty
  large : (rest side).Nonempty
  left : Reads side l
  right : Reads (rest side) r

def Cut.value (b : Cut K I J) (x : I → J) := b.l x * b.r x

def HasLength (f : Tensor K I J) (n : ℕ) :=
  ∃ b : Fin n → Cut K I J, ∀ x, f x = ∑ i, (b i).value x

def Exact (f : Tensor K I J) (n : ℕ) :=
  HasLength f n ∧ ∀ m, HasLength f m → n ≤ m

section
variable (S : Finset I)

lemma mark_rest : mark (rest S) = 1 - mark S := by
  ext i
  by_cases h : i ∈ S <;> simp [mark, h]

omit [Fintype J] in
lemma pick_sum (x : I → J) : pick S x + pick (rest S) x = graph x := by
  funext p
  by_cases h : p.1 ∈ S <;> simp [pick, h]

omit [Fintype I] [Fintype J] in
lemma pick_agree {x y : I → J} (he : pick S x = pick S y) :
    ∀ i ∈ S, x i = y i := by
  intro i hi
  have h := congrFun he (i, y i)
  simpa [pick, graph, hi] using h

omit [Fintype J] in
lemma pick_join (x y : I → J) :
    pick S x + pick (rest S) y = graph (fun i => if i ∈ S then x i else y i) := by
  funext p
  by_cases h : p.1 ∈ S <;> simp [pick, graph, h]

def encode (f : Tensor K I J) : Poly K (I × J) :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset (univ.image (pick S : (I → J) → _))
    (fun a => if h : ∃ x, pick S x = a then f h.choose else 0) (by
      intro a h
      by_cases e : ∃ x : I → J, pick S x = a
      · exact mem_image.mpr ⟨e.choose, mem_univ _,e.choose_spec⟩
      · exact (h (dif_neg e)).elim)

lemma encoded {f : Tensor K I J} {a : Ex (I × J)} (h : (encode S f).coeff a ≠ 0) :
    ∃ x, pick S x = a := by
  by_contra hn
  exact h (dif_neg hn)

lemma encode_get {f : Tensor K I J} (hf : Reads S f) (x : I → J) :
    (encode S f).coeff (pick S x) = f x := by
  have h : ∃ y, pick S y = pick S x := ⟨x,rfl⟩
  change (if e : ∃ y, pick S y = pick S x then f e.choose else 0) = _
  rw [dif_pos h]
  exact hf _ _ (pick_agree S h.choose_spec)

lemma encode_degree (f : Tensor K I J) :
    (rows I J).Homog (mark S) (encode S f) := by
  intro a ha
  obtain ⟨x,rfl⟩ := encoded _ ha
  exact rows_pick ..

end

namespace Cut
def form (b : Cut K I J) := encode b.side b.l * encode (rest b.side) b.r

lemma form_support (b : Cut K I J) {a : Ex (I × J)} (h : b.form.coeff a ≠ 0) :
    ∃ x, graph x = a := by
  obtain ⟨_,hl,_,hr,rfl⟩ := factor_coeff h
  obtain ⟨x,rfl⟩ := encoded _ hl
  obtain ⟨y,rfl⟩ := encoded _ hr
  exact ⟨_, (pick_join _ x y).symm⟩

lemma form_get (b : Cut K I J) (x : I → J) : b.form.coeff (graph x) = b.value x := by
  unfold form
  rw [coeff_mul, sum_eq_single (pick b.side x)]
  · rw [sum_eq_single (pick (rest b.side) x)]
    · rw [if_pos (pick_sum _ _), encode_get _ b.left, encode_get _ b.right]
      rfl
    · intro a _ h
      exact if_neg fun e => h (add_left_cancel (e.trans (pick_sum _ _).symm))
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  · intro a ha hn
    apply sum_eq_zero
    intro d hd
    refine if_neg fun e => hn ?_
    obtain ⟨y,rfl⟩ := encoded _ (Finsupp.mem_support_iff.mp ha)
    obtain ⟨z,rfl⟩ := encoded _ (Finsupp.mem_support_iff.mp hd)
    rw [pick_join] at e
    have he := graph_injective e
    subst x
    funext p
    by_cases h : p.1 ∈ b.side <;> simp [pick, graph, h]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

end Cut

variable {T : Type} (t : Finset T) (b : T → Cut K I J) {f : Tensor K I J}

lemma Full.forms (hf : Full f) (he : ∀ x, f x = ∑ i ∈ t, (b i).value x) :
    Matching (∑ i ∈ t, (b i).form) := by
  have hg (x : I → J) : (∑ i ∈ t, (b i).form).coeff (graph x) = f x := by
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Cut.form_get, ← he]
  intro a
  constructor
  · intro ha
    have ha' := ha
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha'
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ha'
    obtain ⟨x,rfl⟩ := (b i).form_support hi
    rw [hg] at ha
    exact ⟨Equiv.ofBijective _ ((hf x).mp ha), rfl⟩
  · rintro ⟨σ,rfl⟩
    rw [hg]
    exact (hf _).mpr σ.bijective

theorem Full.cover (hf : Full f) (he : ∀ x, f x = ∑ i ∈ t, (b i).value x)
    {n : ℕ} [NeZero n] (ht : t.card < n) (e : I ≃ Mu n) (a : J ≃ Mu n) :
    ∃ i ∈ t, Balanced (b i).side e := by
  apply (hf.forms t b he).cover t (fun i => (b i).side)
    (fun i => encode (b i).side (b i).l) (fun i => encode (rest (b i).side) (b i).r)
    (fun _ _ => encode_degree _ _) _ rfl ht e a
  intro i _
  rw [← mark_rest]
  exact encode_degree _ _

end MatchRank

#print axioms MatchRank.mem_rest
#print axioms MatchRank.rest_rest
#print axioms MatchRank.card_rest
#print axioms MatchRank.mark_rest
#print axioms MatchRank.pick_sum
#print axioms MatchRank.pick_agree
#print axioms MatchRank.pick_join
#print axioms MatchRank.encoded
#print axioms MatchRank.encode_get
#print axioms MatchRank.encode_degree
#print axioms MatchRank.Cut.form_support
#print axioms MatchRank.Cut.form_get
#print axioms MatchRank.Full.forms
#print axioms MatchRank.Full.cover
