import CycleCertificate
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open CycleCertificate

namespace WeightedCycle

def realAdjacency : Matrix V V ℝ := cycle.map (Nat.castRingHom ℝ)

noncomputable def weighted : Matrix V V ℝ :=
  (1 / 6 : ℝ) • !![0,0,0,4,1,1;0,0,0,1,4,1;0,0,0,1,1,4;
                    4,1,1,0,0,0;1,4,1,0,0,0;1,1,4,0,0,0]

noncomputable def changeBasis : Matrix V V ℝ :=
  (1 / 3 : ℝ) • !![3,0,0,0,0,0;0,3,0,0,0,0;0,0,3,0,0,0;
                    0,0,0,2,2,-1;0,0,0,-1,2,2;0,0,0,2,-1,2]

theorem realAdjacency_symm : realAdjacency.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem realAdjacency_entry (i j : V) :
    realAdjacency i j = 0 ∨ realAdjacency i j = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [realAdjacency, cycle]

theorem realAdjacency_loop (i : V) : realAdjacency i i = 0 := by
  fin_cases i <;> norm_num [realAdjacency, cycle]

theorem realAdjacency_row (i : V) : (∑ j, realAdjacency i j) = 2 := by
  fin_cases i <;> norm_num [realAdjacency, cycle, Fin.sum_univ_succ]

theorem weighted_stochastic : weighted ∈ doublyStochastic ℝ V := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weighted]
  · intro i
    fin_cases i <;> norm_num [weighted, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [weighted, Fin.sum_univ_succ]

theorem weighted_symm : weighted.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem left_inverse : changeBasis * changeBasis.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [changeBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ]

private theorem right_inverse : changeBasis.transpose * changeBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [changeBasis, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ]

private theorem conjugacy_row (i : V) :
    ∀ j : V, (changeBasis * ((1 / 2 : ℝ) • realAdjacency)) i j =
      (weighted * changeBasis) i j := by
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [changeBasis, weighted, realAdjacency, cycle, Matrix.mul_apply, Fin.sum_univ_succ]

theorem weighted_conj : IsConj ((1 / 2 : ℝ) • realAdjacency) weighted := by
  exact ⟨⟨changeBasis, changeBasis.transpose, left_inverse, right_inverse⟩,
    Matrix.ext conjugacy_row⟩

theorem permutation_apply (M : Matrix V V ℝ) (σ : Equiv.Perm V) (i j : V) :
    ((σ.permMatrix ℝ).transpose * M * σ.permMatrix ℝ) i j =
      M (σ.symm i) (σ.symm j) := by
  rw [Matrix.transpose_permMatrix]
  have h₁ : (σ⁻¹).permMatrix ℝ * M = M.submatrix σ.symm id :=
    PEquiv.toMatrix_toPEquiv_mul σ.symm M
  rw [h₁]
  have h₂ : (M.submatrix σ.symm id) * σ.permMatrix ℝ =
      (M.submatrix σ.symm id).submatrix id σ.symm :=
    PEquiv.mul_toMatrix_toPEquiv (M.submatrix σ.symm id) σ
  rw [h₂]
  rfl

theorem weighted_not_permutation (σ : Equiv.Perm V) :
    weighted ≠ (σ.permMatrix ℝ).transpose * ((1 / 2 : ℝ) • realAdjacency) * σ.permMatrix ℝ := by
  intro h
  have eq := congrArg (fun M : Matrix V V ℝ => M 0 3) h
  rw [permutation_apply] at eq
  rcases realAdjacency_entry (σ.symm 0) (σ.symm 3) with hv | hv
  all_goals norm_num [weighted, hv] at eq

end WeightedCycle
