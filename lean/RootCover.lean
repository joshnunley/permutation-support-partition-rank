import MatchingOrder
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The cover by subset-sum hyperplanes, for a full permutation support
over an arbitrary field. Only the test functions take complex values. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

abbrev Mu (n : ℕ) := rootsOfUnity n ℂ

instance muFintype {n : ℕ} [NeZero n] : Fintype (Mu n) := Fintype.ofFinite _

lemma mu_card (n : ℕ) [NeZero n] : Fintype.card (Mu n) = n :=
  Nat.card_eq_fintype_card.symm.trans (Complex.card_rootsOfUnity n)

def root {n : ℕ} (a : Mu n) : ℂ := a.val.val

lemma root_ne {n : ℕ} (a : Mu n) : root a ≠ 0 := a.val.ne_zero

lemma root_inj (n : ℕ) : Function.Injective (@root n) :=
  fun _ _ h => Subtype.ext (Units.ext h)

@[simp] lemma root_mul {n : ℕ} (a b : Mu n) : root (a * b) = root a * root b := rfl

def mark (S : Finset I) : I → ℤ := fun i => if i ∈ S then 1 else 0

lemma weighted_mark (z : I → ℂ) (S : Finset I) :
    weighted z (mark S) = ∑ i ∈ S, z i := by
  simp [weighted, mark, mul_ite]

def pick (S : Finset I) (x : I → J) : Ex (I × J) :=
  fun p => if p.1 ∈ S then graph x p else 0

@[simp] lemma rows_pick (S : Finset I) (x : I → J) :
    (rows I J).wt (pick S x) = mark S := by
  funext i
  by_cases e : i ∈ S <;> simp [rows_apply, pick, e, mark, graph]

variable {n : ℕ} [NeZero n]

def Balanced (S : Finset I) (e : I ≃ Mu n) : Prop := (∑ i ∈ S, root (e i)) = 0

theorem Matching.cover {f : Poly K (I × J)} (hf : Matching f)
    {T : Type} (t : Finset T) (S : T → Finset I) (q h : T → Poly K (I × J))
    (hq : ∀ i ∈ t, (rows I J).Homog (mark (S i)) (q i))
    (hh : ∀ i ∈ t, (rows I J).Homog (1 - mark (S i)) (h i))
    (he : f = ∑ i ∈ t, q i * h i)
    (ht : t.card < n) (e : I ≃ Mu n) (a : J ≃ Mu n) :
    ∃ i ∈ t, Balanced (S i) e := by
  let Z := (univ : Finset (Mu n)).image root
  have hz : Z.card = n := by
    rw [card_image_of_injective _ (root_inj _), card_univ, mu_card]
  have hne : Z.Nonempty := card_pos.mp (hz.symm ▸ NeZero.pos n)
  have ho : Obstruction (rows I J) f 1 (weighted (root ∘ e)) n := by
    apply (congrArg (Obstruction (rows I J) f 1 (weighted (root ∘ e))) hz).mp
    apply hf.obstruction _ (root ∘ a) _ hne
    intro z h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    refine ⟨(e.trans (Equiv.mulLeft b⁻¹)).trans a.symm, fun i => ?_⟩
    simp [← root_mul]
  let σ := e.trans a.symm
  let b (i : T) := pick (S i) σ
  have hl : ∀ i ∈ t, (rows I J).Homog ((rows I J).wt (b i)) (q i) := by
    simpa only [b, rows_pick] using hq
  have hr : ∀ i ∈ t, (rows I J).Homog (1 - (rows I J).wt (b i)) (h i) := by
    simpa only [b, rows_pick] using hh
  let ordJ : LinearOrder J := LinearOrder.lift' _ (Fintype.equivFin J).injective
  let ordV : LinearOrder (I × J) := LinearOrder.lift' _ (Fintype.equivFin (I × J)).injective
  obtain ⟨i,hi,hw⟩ := ho.cover b q h (priority σ) (priority_inj σ) t hl hr he ht
  rw [show b i = pick (S i) σ from rfl, rows_pick, weighted_mark] at hw
  exact ⟨i,hi,hw⟩

end MatchRank

#print axioms MatchRank.mu_card
#print axioms MatchRank.root_ne
#print axioms MatchRank.root_inj
#print axioms MatchRank.root_mul
#print axioms MatchRank.weighted_mark
#print axioms MatchRank.rows_pick
#print axioms MatchRank.Matching.cover
