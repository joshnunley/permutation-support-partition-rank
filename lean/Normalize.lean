import Signs

/-! The ratios found from a star normalize all coefficients simultaneously. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {a : I} {f : Tensor K I J}


def leaves (r : Others a → J → K) (σ : I ≃ J) := ∏ i, r i (σ i.val)

omit [Fintype J] in
lemma leaves_ne {r : Others a → J → K} (hr : ∀ t b, r t b ≠ 0) (σ : I ≃ J) :
    leaves r σ ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hr i _

omit [Fintype J] in
lemma leaves_swap (r : Others a → J → K) (σ : I ≃ J) {i j : Others a} (h : i ≠ j) :
    ∃ p, leaves r σ = r i (σ i.val) * r j (σ j.val) * p ∧
      leaves r (switched σ i.val j.val) = r i (σ j.val) * r j (σ i.val) * p := by
  let s := (univ.erase i).erase j
  have hprod (τ : I ≃ J) : leaves r τ =
      r i (τ i.val) * r j (τ j.val) * ∏ k ∈ s, r k (τ k.val) := by
    unfold leaves
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (show j ∈ univ.erase i by
      simp [h.symm]), mul_assoc]
  refine ⟨_,hprod σ,?_⟩
  rw [hprod, switched_left, switched_right]
  apply congrArg (r i (σ j.val) * r j (σ i.val) * ·)
  apply prod_congr rfl
  intro k hk
  have hi : k.val ≠ i.val := fun e => (mem_erase.mp (mem_erase.mp hk).2).1 (Subtype.ext e)
  have hj : k.val ≠ j.val := fun e => (mem_erase.mp hk).1 (Subtype.ext e)
  rw [switched_other _ hi hj]

def normalized (e : I ≃ J) (r : Others a → J → K) (f : Tensor K I J) (σ : I ≃ J) :=
  f σ / (sgn K e σ * leaves r σ)

omit [Fintype J] in
lemma same_ratio (e σ : I ≃ J) {r : Others a → J → K}
    (hr : ∀ t b, r t b ≠ 0) {i j : Others a} (hne : i ≠ j)
    (h : f σ * r i (σ j.val) * r j (σ i.val) +
      f (switched σ i.val j.val) * r j (σ j.val) * r i (σ i.val) = 0) :
    normalized e r f σ = normalized e r f (switched σ i.val j.val) := by
  unfold normalized
  rw [div_eq_div_iff (mul_ne_zero (sgn_ne _ _) (leaves_ne hr _))
    (mul_ne_zero (sgn_ne _ _) (leaves_ne hr _))]
  obtain ⟨p,h₁,h₂⟩ := leaves_swap r σ hne
  rw [h₁,h₂,sgn_switch _ _ (show i.val ≠ j.val from fun h => hne (Subtype.ext h))]
  linear_combination -sgn K e σ * p * h

def fillHub (a : I) (w : J → K) (r : Others a → J → K) (i : I) :=
  if h : i ≠ a then r ⟨i,h⟩ else w

omit [Fintype J] in
lemma prod_hub (w : J → K) (r : Others a → J → K) (σ : I ≃ J) :
    (∏ i, fillHub a w r i (σ i)) = w (σ a) * leaves r σ := by
  rw [← mul_prod_erase _ _ (mem_univ a),
    prod_subtype _ (show ∀ i, i ∈ univ.erase a ↔ i ≠ a by simp)]
  have he : fillHub a w r a = w := dif_neg (not_not.mpr rfl)
  rw [he]
  apply congrArg (w (σ a) * ·)
  unfold leaves
  apply prod_congr rfl
  intro i _
  exact congrFun (dif_pos i.prop) _

theorem normalize (e : I ≃ J) (hf : Full f) {r : Others a → J → K}
    (hr : ∀ t b, r t b ≠ 0)
    (h : ∀ (σ : I ≃ J) (i j : Others a), i ≠ j →
      f σ * r i (σ j.val) * r j (σ i.val) +
      f (switched σ i.val j.val) * r j (σ j.val) * r i (σ i.val) = 0) :
    ScaledDet e f := by
  let π (x : J) := e.trans (Equiv.swap (e a) x)
  have hp (x : J) : π x a = x := Equiv.swap_apply_left ..
  let w (x : J) := normalized e r f (π x)
  have hw (x : J) : w x ≠ 0 := div_ne_zero (hf.ne _) (mul_ne_zero (sgn_ne _ _) (leaves_ne hr _))
  refine ⟨fillHub a w r, ?_, ?_⟩
  · intro i j
    unfold fillHub
    split
    · exact hr _ _
    · exact hw _
  · intro x
    by_cases hx : Function.Bijective x
    · let σ := Equiv.ofBijective x hx
      change f σ = detTable K e σ * ∏ i, fillHub a w r i (σ i)
      rw [prod_hub, det_eq]
      have he : normalized e r f σ = w (σ a) := fixed_slot (normalized e r f)
        (fun τ i j hn => same_ratio e τ hr hn (h τ i j hn)) σ (π (σ a)) (hp _).symm
      have eq := (div_eq_iff (mul_ne_zero (sgn_ne e σ) (leaves_ne hr σ))).mp he
      rw [eq]
      ring
    · have hf' := not_not.mp (mt (hf x).mp hx)
      have hd := not_not.mp (mt (det_full (K := K) e x).mp hx)
      rw [hf',hd,zero_mul]

theorem Full.rigid (hf : Full f) (hn : 1 < Fintype.card I)
    (e : I ≃ J) {m : ℕ} (hm : m < Fintype.card I) (hl : HasLength f m) : ScaledDet e f := by
  have hj := (Fintype.card_congr e).symm
  obtain ⟨hbig,hev,_,i,⟨s⟩⟩ := hf.short hn hj hm hl
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Others i) by rw [others_card]; omega)
  obtain ⟨_,hr,he⟩ := s.field_weights hf (s.lin_ne hf hbig hev hj) hj (e i) t
  exact normalize e hf hr he

end MatchRank

#print axioms MatchRank.leaves_ne
#print axioms MatchRank.leaves_swap
#print axioms MatchRank.same_ratio
#print axioms MatchRank.prod_hub
#print axioms MatchRank.normalize
#print axioms MatchRank.Full.rigid
