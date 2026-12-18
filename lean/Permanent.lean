import RowExpansion

/-! The exact partition rank of the permanent outside characteristic two. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}

lemma Full.short (hf : Full f) (hn : 1 < Fintype.card I)
    (hj : Fintype.card J = Fintype.card I) {m : ℕ} (hm : m < Fintype.card I)
    (hl : HasLength f m) :
    3 < Fintype.card I ∧ Even (Fintype.card I) ∧ m = Fintype.card I - 1 ∧
      ∃ c, Nonempty (StarForm f c) := by
  obtain ⟨b,hb⟩ := hl
  have : NeZero (Fintype.card I) := ⟨by omega⟩
  have ht := hf.tight b hb hn rfl hj (by simpa using hm)
  have hlen := ht.length
  rw [Fintype.card_fin] at hlen
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Fin m) by rw [Fintype.card_fin]; omega)
  obtain ⟨e,he⟩ := ht.hit i
  have hbal : Balanced (b i).side e := (balanced_side hn).mp he
  have h₁ := hbal.size (b i).small
  have h₂ := ((balanced_rest hn).mpr hbal).size (b i).large
  have h₃ := card_rest (b i).side
  have hbig : 3 < Fintype.card I := by omega
  exact ⟨hbig, ht.even hn, hlen,
    (hf.star b hb (by omega) rfl hj (by simpa using hm)).2.2⟩

open MvPolynomial

theorem StarForm.char_two (s : StarForm (permanent K I J) a) (hn : 3 < Fintype.card I)
    (hev : Even (Fintype.card I)) (hj : Fintype.card J = Fintype.card I) :
    (2 : K) = 0 := by
  have hl := s.lin_ne permanent_full hn hev hj
  obtain ⟨b,c,_,hbc,_,_⟩ := three (T := J) (by omega)
  let v (i : Others a) := scaled s.lin b i c
  have hp (i j : Others a) (hij : i ≠ j) : v i + v j = 0 := by
    have hn' : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    obtain ⟨σ,hi,hj'⟩ := send_pair hj hn' hbc
    have h := s.swap permanent_full hl σ hij
    simpa only [permanent_eq, map_one, one_mul, hi, hj', v] using h
  obtain ⟨i,j,k,hij,hjk,hik⟩ := three (T := Others a) (by rw [others_card]; omega)
  have h : (2 : MvPolynomial J K) * v i = 0 := by
    linear_combination hp i j hij + hp i k hik - hp j k hjk
  have hz := (mul_eq_zero.mp h).resolve_right (scaled_ne _ _ hl _ _)
  apply C_injective J K
  simpa only [map_ofNat, map_zero] using hz

/-- Over any field where 2 is nonzero, an n by n permanent requires exactly
n partition products, for all n ≥ 2. This includes every odd characteristic. -/
theorem permanent_exact (h2 : (2 : K) ≠ 0) (hn : 1 < Fintype.card I)
    (hj : Fintype.card J = Fintype.card I) :
    Exact (permanent K I J) (Fintype.card I) := by
  refine ⟨hj ▸ expansion _ hn, ?_⟩
  intro m hl
  by_contra! hm
  obtain ⟨hbig,hev,_,a,⟨s⟩⟩ := permanent_full.short hn hj hm hl
  exact h2 (s.char_two hbig hev hj)

end MatchRank

#print axioms MatchRank.Full.short
#print axioms MatchRank.StarForm.char_two
#print axioms MatchRank.permanent_exact
