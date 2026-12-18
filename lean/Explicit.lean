import Tables

/-! Statements using only ordinary Lean and Mathlib types and predicates.
The two functions in the term indexed by t have independent arbitrary
tables on the indicated coordinate sets. -/

noncomputable section
open scoped Classical
open MatchRank

variable {n : ℕ} {K : Type} [Field K]

lemma MatchRank.scaled_test {f : (Fin n → Fin n) → K}
    (hf : ∀ x, f x ≠ 0 ↔ Function.Bijective x) :
    ScaledDet (Equiv.refl _) f ↔
      ∃ w : Fin n → Fin n → K, (∀ i j, w i j ≠ 0) ∧
        ∀ σ : Equiv.Perm (Fin n), f σ =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, w i (σ i) := by
  have hsign (σ : Equiv.Perm (Fin n)) :
      sgn K (Equiv.refl _) σ = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
    simp only [sgn, Equiv.refl_symm, Equiv.trans_refl]
    congr
    exact Subsingleton.elim _ _
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,fun σ => ?_⟩
    rw [he,det_eq,hsign]
  · rintro ⟨w,hw,he⟩
    refine ⟨w,hw,fun x => ?_⟩
    by_cases h : Function.Bijective x
    · let σ := Equiv.ofBijective x h
      change f σ = detTable K (Equiv.refl _) σ * ∏ i, w i (σ i)
      rw [det_eq,hsign]
      exact he σ
    · rw [not_not.mp (mt (hf x).mp h),detTable,dif_neg h,zero_mul]

/-- Exact partition rank on the entire permutation support. -/
theorem matching_partition_rank (hn : 2 ≤ n) (f : (Fin n → Fin n) → K)
    (hf : ∀ x, f x ≠ 0 ↔ Function.Bijective x) :
    IsLeast {m : ℕ | ∃ (S : Fin m → Finset (Fin n))
      (L : ∀ t, (↥(S t) → Fin n) → K)
      (R : ∀ t, ({i : Fin n // i ∉ S t} → Fin n) → K),
      (∀ t, 0 < (S t).card ∧ (S t).card < n) ∧
      ∀ x : Fin n → Fin n, f x = ∑ t, L t (fun i => x i.val) * R t (fun i => x i.val)}
    (if 4 ≤ n ∧ Even n ∧
      (∃ w : Fin n → Fin n → K, (∀ i j, w i j ≠ 0) ∧
        ∀ σ : Equiv.Perm (Fin n), f σ =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, w i (σ i)) then n - 1 else n) := by
  have : NeZero n := ⟨by omega⟩
  have h := (classification (f := f) hf (Equiv.refl _) (by rw [Fintype.card_fin]; omega)).least
  simpa only [Fintype.card_fin, scaled_test hf, Nat.lt_iff_add_one_le] using h

/-- Exact partition rank of the permanent. -/
theorem permanent_partition_rank (K : Type) [Field K] (hn : 2 ≤ n) :
    IsLeast {m : ℕ | ∃ (S : Fin m → Finset (Fin n))
      (L : ∀ t, (↥(S t) → Fin n) → K)
      (R : ∀ t, ({i : Fin n // i ∉ S t} → Fin n) → K),
      (∀ t, 0 < (S t).card ∧ (S t).card < n) ∧
      ∀ x : Fin n → Fin n, (if Function.Bijective x then (1 : K) else 0) =
        ∑ t, L t (fun i => x i.val) * R t (fun i => x i.val)}
    (if 4 ≤ n ∧ Even n ∧ (2 : K) = 0 then n - 1 else n) := by
  have : NeZero n := ⟨by omega⟩
  have h := (permanent_all (I := Fin n) (J := Fin n) K (by rw [Fintype.card_fin]; omega) rfl).least
  have he (x : Fin n → Fin n) :
      permanent K _ _ x = if Function.Bijective x then (1 : K) else 0 := by
    by_cases hb : Function.Bijective x
    · rw [permanent, if_pos hb, if_pos hb]
    · rw [permanent, if_neg hb, if_neg hb]
  simpa only [he, Fintype.card_fin, Nat.lt_iff_add_one_le] using h

#print axioms MatchRank.scaled_test
#print axioms matching_partition_rank
#print axioms permanent_partition_rank
