import Specialize
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-! Row and column gradings and the perfect-matching support condition. -/

noncomputable section
open scoped Classical
open Finset
namespace MatchRank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

section
variable {V : Type} [Fintype V] (e : V ≃ I × J)

def blockSum : Ex V →+ (I → ℤ) where
  toFun x i := ↑(∑ j, x (e.symm (i,j)))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [sum_add_distrib]

omit [Fintype I] [Fintype V] in
lemma block_bound (x : Ex V) (v : V) : x v ≤ (blockSum e x (e v).1).toNat := by
  let i := (e v).1
  let j := (e v).2
  have h : x (e.symm (i,j)) ≤ ∑ b, x (e.symm (i,b)) :=
    single_le_sum (f := fun b => x (e.symm (i,b))) (fun b _ => Nat.zero_le _) (mem_univ j)
  change x v ≤ (↑(∑ b, x (e.symm (i,b))) : ℤ).toNat
  rw [Int.toNat_natCast]
  simpa [i, j] using h

def blocks : Grade V (I → ℤ) where
  wt := blockSum e
  pos x := fun i => Int.natCast_nonneg _
  nz x h := by
    funext v
    have h' := block_bound e x v
    rw [h] at h'
    exact Nat.eq_zero_of_le_zero h'
  fin d := by
    apply (Set.finite_Iic (fun v => (d (e v).1).toNat)).subset
    intro x hx v
    change blockSum e x = d at hx
    rw [← hx]
    exact block_bound e x v
end

def rows (I J : Type) [Fintype I] [Fintype J] := blocks (Equiv.refl (I × J))
def cols (I J : Type) [Fintype I] [Fintype J] := blocks (Equiv.prodComm J I).symm

lemma rows_apply (x : Ex (I × J)) (i : I) :
    (rows I J).wt x i = ↑(∑ j, x (i,j)) := rfl

lemma cols_apply (x : Ex (I × J)) (j : J) :
    (cols I J).wt x j = ↑(∑ i, x (i,j)) := rfl

def graph (σ : I → J) : Ex (I × J) := fun p => if σ p.1 = p.2 then 1 else 0

omit [Fintype I] [Fintype J] in
lemma graph_injective : Function.Injective (graph : (I → J) → _) := by
  intro σ τ h
  funext i
  have he := congrFun h (i, τ i)
  simpa [graph] using he

@[simp] lemma rows_graph (σ : I → J) : (rows I J).wt (graph σ) = 1 := by
  ext i
  simp [rows_apply, graph]

@[simp] lemma cols_graph (σ : I ≃ J) : (cols I J).wt (graph σ) = 1 := by
  ext j
  have he (i : I) : σ i = j ↔ i = σ.symm j := by rw [← σ.injective.eq_iff, σ.apply_symm_apply]
  simp [cols_apply, graph, he]

/-- Exact support, with arbitrary nonzero coefficients. -/
def Matching (f : Poly K (I × J)) :=
  ∀ x, f.coeff x ≠ 0 ↔ ∃ σ : I ≃ J, graph σ = x

def weighted (z : I → ℂ) : (I → ℤ) →+ ℂ where
  toFun d := ∑ i, z i * (d i : ℂ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, sum_add_distrib]

lemma score (w : I → ℂ) (v : J → ℂ) (z : ℂ) (x : Ex (I × J)) :
    weighted w ((rows I J).wt x) - z * weighted v ((cols I J).wt x) =
    ∑ i, ∑ j, (w i - z * v j) * (x (i,j) : ℂ) := by
  simp only [weighted, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rows_apply, cols_apply,
    Int.cast_sum, Int.cast_natCast, Nat.cast_sum, mul_sum, sub_mul, sum_sub_distrib, mul_assoc]
  rw [sum_comm (f := fun j i => z * (v j * (x (i,j) : ℂ)))]

lemma erase_graph (w : I → ℂ) (v : J → ℂ) (z : ℂ) (σ : I ≃ J)
    (h : ∀ i, w i = z * v (σ i)) (x : Ex (I × J)) :
    weighted w ((rows I J).wt (away (graph σ) x)) -
      z * weighted v ((cols I J).wt (away (graph σ) x)) =
      weighted w ((rows I J).wt x) - z * weighted v ((cols I J).wt x) := by
  rw [score, score]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : σ i = j
  · subst j
    simp [h]
  · simp [away, graph, e]

end MatchRank

#print axioms MatchRank.block_bound
#print axioms MatchRank.rows_apply
#print axioms MatchRank.cols_apply
#print axioms MatchRank.graph_injective
#print axioms MatchRank.rows_graph
#print axioms MatchRank.cols_graph
#print axioms MatchRank.score
#print axioms MatchRank.erase_graph
