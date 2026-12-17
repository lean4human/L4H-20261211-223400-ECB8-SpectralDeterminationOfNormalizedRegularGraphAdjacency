import CycleCertificate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open CycleCertificate Matrix Finset

namespace CycleDegrees

def degree (c : BitVec 15) (i : V) : ℕ := ∑ j, adjacency c i j

private theorem adj_symm (c : BitVec 15) (i j : V) :
    adjacency c i j = adjacency c j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp only [adjacency, ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [index_symm i j]

private theorem adj_square_entry (c : BitVec 15) (i j : V) :
    adjacency c i j * adjacency c i j = adjacency c i j := by
  by_cases h : i=j
  · simp [adjacency, h]
  · simp only [adjacency, ite_eq_right h]
    cases c.getLsbD (index i j).val <;> rfl

private theorem diag_square (c : BitVec 15) (i : V) :
    ((adjacency c)^2) i i = degree c i := by
  rw [pow_two, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← adj_symm c i j, adj_square_entry]

private theorem square_symm (c : BitVec 15) (i j : V) :
    ((adjacency c)^2) i j = ((adjacency c)^2) j i := by
  simp only [pow_two, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [adj_symm c i k, adj_symm c k j, mul_comm]

private theorem sum_square (c : BitVec 15) :
    (∑ i : V, ∑ j : V, ((adjacency c)^2) i j) = ∑ i : V, degree c i ^ 2 := by
  calc
    _ = ∑ i : V, ∑ k : V, adjacency c i k * degree c k := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_two, Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [degree, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, pow_two]
      congr 1
      unfold degree
      exact Finset.sum_congr rfl (fun i _ => adj_symm c i k)

theorem deg_two (c : BitVec 15) (h₂ : walkTwo c = 12) (h₄ : walkFour c = 36) :
    ∀ i, degree c i = 2 := by
  have sumDeg : (∑ i : V, degree c i) = 12 := by
    simpa only [walkTwo, Matrix.trace, Matrix.diag_apply, diag_square] using h₂
  let A := (adjacency c)^2
  have degreeBound : (∑ i : V, degree c i ^ 2) + (∑ i : V, degree c i ^ 2) ≤
      walkFour c + ∑ i : V, degree c i := by
    have perCell (i j : V) :
        A i j + (if i=j then degree c i ^ 2 else 0) ≤
          A i j * A j i + (if i=j then degree c i else 0) := by
      by_cases h : i = j
      · subst j
        have hd : A i i = degree c i := diag_square c i
        simp [hd, pow_two, add_comm]
      · simp only [ite_eq_right h, add_zero, A]
        rw [← square_symm c i j]
        generalize ((adjacency c)^2) i j = t
        cases t with
        | zero => simp
        | succ t => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have summed : (∑ i : V, ∑ j : V, (A i j + (if i=j then degree c i ^ 2 else 0))) ≤
        ∑ i : V, ∑ j : V, (A i j * A j i + (if i=j then degree c i else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => perCell i j
    have hf : walkFour c = ∑ i : V, ∑ j : V, A i j * A j i := by
      simp only [walkFour, show (4 : ℕ) = 2+2 by decide, pow_add, A, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply]
    rw [hf]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at summed
    change (∑ i : V, ∑ j : V, ((adjacency c)^2) i j) + (∑ i : V, degree c i ^ 2) ≤
       (∑ i : V, ∑ j : V, A i j * A j i) + ∑ i : V, degree c i at summed
    rwa [sum_square] at summed
  have bound : (∑ i : V, degree c i ^ 2) ≤ 24 := by omega
  have sumDegInt : (∑ i : V, (degree c i : ℤ)) = 12 := by exact_mod_cast sumDeg
  have boundInt : (∑ i : V, (degree c i : ℤ)^2) ≤ 24 := by exact_mod_cast bound
  have expanded : (∑ i : V, ((degree c i : ℤ) - 2)^2) =
      (∑ i : V, (degree c i : ℤ)^2) - 4 * (∑ i : V, (degree c i : ℤ)) + 24 := by
    have e (i : V) : ((degree c i : ℤ) - 2)^2 =
        (degree c i : ℤ)^2 - 4 * (degree c i : ℤ) + 4 := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    norm_num
  have zero : (∑ i : V, ((degree c i : ℤ) - 2)^2) = 0 := by
    have nonneg := Finset.sum_nonneg (s := (Finset.univ : Finset V))
      (f := fun i => ((degree c i : ℤ) - 2)^2) fun i _ => sq_nonneg _
    linarith
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((degree c j : ℤ)-2))).mp zero i (Finset.mem_univ _)
  rw [pow_two] at hz
  have hlin : (degree c i : ℤ) = 2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hz).elim id id)
  exact_mod_cast hlin

def passes (c : BitVec 15) : Prop :=
  (∀ i : V, Nat.beq (degree c i) 2 = true) ∧ walkThree c = 0

instance (c : BitVec 15) : Decidable (passes c) := by
  unfold passes
  infer_instance

end CycleDegrees
