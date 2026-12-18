import Leading

/-! The leading exponent of a product is the sum of the leading exponents. -/
noncomputable section
open scoped Classical Pointwise
open Finset
namespace MatchRank

variable {K V L : Type} [Field K]

lemma coeff_mul (p q : Poly K V) (x : Ex V) :
    (p * q).coeff x = ∑ a ∈ p.coeff.support, ∑ b ∈ q.coeff.support,
      if a + b = x then p.coeff a * q.coeff b else 0 :=
  AddMonoidAlgebra.coeff_mul p q x

lemma factor_coeff {p q : Poly K V} {x : Ex V} (h : (p * q).coeff x ≠ 0) :
    ∃ a, p.coeff a ≠ 0 ∧ ∃ b, q.coeff b ≠ 0 ∧ a + b = x := by
  rw [coeff_mul] at h
  obtain ⟨a,ha,h'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,hb,he⟩ := exists_ne_zero_of_sum_ne_zero h'
  exact ⟨a,Finsupp.mem_support_iff.mp ha,b,Finsupp.mem_support_iff.mp hb,
    by by_contra h; exact he (if_neg h)⟩

def mono (K : Type) [Field K] {V : Type} (x : Ex V) : Poly K V :=
  AddMonoidAlgebra.single x 1

@[simp] lemma mono_ne {x y : Ex V} : (mono K x).coeff y ≠ 0 ↔ x = y := by
  change (Finsupp.single x (1 : K)) y ≠ 0 ↔ _
  simp [Finsupp.single_apply]

variable [LinearOrder L]

lemma mono_leads (o : Ex V → L) (x : Ex V) : Leads o (mono K x) x :=
  ⟨mono_ne.mpr rfl, fun _ h => le_of_eq (congrArg _ (mono_ne.mp h).symm)⟩

variable [AddCommMonoid L] [IsOrderedCancelAddMonoid L]

lemma Leads.mul {o : Ex V →+ L} (inj : Function.Injective o)
    {x y : Ex V} {p q : Poly K V} (hp : Leads o p x) (hq : Leads o q y) :
    Leads o (p * q) (x + y) := by
  constructor
  · have hx := Finsupp.mem_support_iff.mpr hp.1
    have hy := Finsupp.mem_support_iff.mpr hq.1
    rw [coeff_mul, sum_eq_single_of_mem x hx]
    · rw [sum_eq_single_of_mem y hy, if_pos rfl]
      · exact mul_ne_zero hp.1 hq.1
      · intro b _ hn
        simp [hn]
    · intro a ha hn
      apply sum_eq_zero
      intro b hb
      refine if_neg (fun e => ?_)
      have ha' := lt_of_le_of_ne (hp.2 a (Finsupp.mem_support_iff.mp ha)) (fun h => hn (inj h))
      have hb' := hq.2 b (Finsupp.mem_support_iff.mp hb)
      have he := congrArg o e
      rw [map_add, map_add] at he
      exact (add_lt_add_of_lt_of_le ha' hb').ne he
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := factor_coeff hz
    rw [map_add, map_add]
    exact add_le_add (hp.2 _ ha) (hq.2 _ hb)

end MatchRank

#print axioms MatchRank.coeff_mul
#print axioms MatchRank.factor_coeff
#print axioms MatchRank.mono_ne
#print axioms MatchRank.mono_leads
#print axioms MatchRank.Leads.mul
