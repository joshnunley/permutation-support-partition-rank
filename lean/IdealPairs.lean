import Sheets

/-!
Use a pair of homogeneous ideals I ≤ J as a presentation of J/I.
After imposing one more factor q, both J/(I+qJ) and (J ∩ (I:q))/I
are killed by q. Both inherit the previous annihilators.
-/

noncomputable section
open scoped Classical
open Finset Module
namespace MatchRank
variable {K V D : Type} [Field K] [AddCommGroup D] [PartialOrder D] {g : Grade V D}


structure Piece (g : Grade V D) (K : Type) [Field K] where
  J : Sheet g K
  I : Sheet g K
  sub : ∀ d, I.part d ≤ J.part d

namespace Piece

def ring (g : Grade V D) (K : Type) [Field K] : Piece g K :=
  ⟨Sheet.full g K, Sheet.empty g K, fun _ => bot_le⟩

variable (P : Piece g K)

def H (d : D) := P.J.dim d - P.I.dim d

def Kills (u : D) (f : Poly K V) :=
  ∀ d p, p ∈ P.J.part d → f * p ∈ P.I.part (u + d)

variable {s : D} {q : Poly K V}

def plus (hq : g.Homog s q) : Piece g K where
  J := P.J
  I := {
    part := fun d => P.I.part d ⊔ (P.J.part (d - s)).map (LinearMap.mulLeft K q)
    degree := by
      intro d p hp
      obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
      apply P.J.degree
      apply Submodule.add_mem
      · exact P.sub d ha
      · rw [LinearMap.mulLeft_apply]
        have h := P.J.stable hb hq
        rwa [add_sub_cancel] at h
    stable := by
      intro d e p r hp hr
      obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
      rw [LinearMap.mulLeft_apply, mul_add]
      apply Submodule.mem_sup.mpr
      refine ⟨_, P.I.stable ha hr, _, ⟨r * b, ?_, rfl⟩, ?_⟩
      · rw [add_sub_assoc]
        exact P.J.stable hb hr
      · rw [LinearMap.mulLeft_apply, mul_left_comm q]
  }
  sub := by
    intro d
    apply sup_le (P.sub _)
    rintro _ ⟨b,hb,rfl⟩
    have h := P.J.stable hb hq
    rwa [add_sub_cancel] at h

def colon (hq : g.Homog s q) : Piece g K where
  I := P.I
  J := {
    part := fun d => P.J.part d ⊓ (P.I.part (s + d)).comap (LinearMap.mulLeft K q)
    degree := fun d p hp => P.J.degree d p hp.1
    stable := by
      intro d e p r hp hr
      refine ⟨P.J.stable hp.1 hr, ?_⟩
      change q * (r * p) ∈ P.I.part (s + (e + d))
      rw [mul_left_comm q, add_left_comm s]
      exact P.I.stable hp.2 hr
  }
  sub := fun _ _ hp => ⟨P.sub _ hp, P.I.stable hp hq⟩

lemma plus_kill (hq : g.Homog s q) : (P.plus hq).Kills s q := by
  intro d p hp
  apply Submodule.mem_sup_right
  exact ⟨p, by rw [add_sub_cancel_left]; exact hp, rfl⟩

lemma colon_kill (hq : g.Homog s q) : (P.colon hq).Kills s q := fun _ _ hp => hp.2

lemma plus_old (hq : g.Homog s q) {u : D} {f : Poly K V} (h : P.Kills u f) :
    (P.plus hq).Kills u f := fun d p hp => Submodule.mem_sup_left (h d p hp)

lemma colon_old (hq : g.Homog s q) {u : D} {f : Poly K V} (h : P.Kills u f) :
    (P.colon hq).Kills u f := fun d p hp => h d p hp.1

lemma Kills.add {P : Piece g K} {u : D} {f h : Poly K V} (hf : P.Kills u f) (hh : P.Kills u h) :
    P.Kills u (f + h) := by
  intro d p hp
  rw [add_mul]
  exact Submodule.add_mem _ (hf d p hp) (hh d p hp)

lemma Kills.mul {P : Piece g K} {u : D} {h : Poly K V} (hq : P.Kills s q)
    (hh : g.Homog (u - s) h) : P.Kills u (q * h) := by
  intro d p hp
  rw [mul_assoc]
  have he := hq _ _ (P.J.stable hp hh)
  rwa [← add_assoc, add_sub_cancel] at he

end Piece
end MatchRank

#print axioms MatchRank.Piece.plus_kill
#print axioms MatchRank.Piece.colon_kill
#print axioms MatchRank.Piece.plus_old
#print axioms MatchRank.Piece.colon_old
#print axioms MatchRank.Piece.Kills.add
#print axioms MatchRank.Piece.Kills.mul
