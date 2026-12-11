import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 0 < k →
    let isAdjacencyMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
      M.IsSymm ∧ (∀ i, M i i = 0) ∧ (∀ i j, M i j = 0 ∨ M i j = 1)
    let isPermutationSimilar (M N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
      ∃ σ : Equiv.Perm (Fin n),
        N = (σ.permMatrix ℝ).transpose * M * σ.permMatrix ℝ
    let isSymmetricDoublyStochastic (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
      M ∈ doublyStochastic ℝ (Fin n) ∧ M.IsSymm
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      isAdjacencyMatrix A →
      (∀ i, Finset.sum Finset.univ (fun j => A i j) = (k : ℝ)) →
      (∀ H : Matrix (Fin n) (Fin n) ℝ,
        isAdjacencyMatrix H → IsConj A H → isPermutationSimilar A H) →
      let normalized : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • A
      isSymmetricDoublyStochastic normalized ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ,
          isSymmetricDoublyStochastic B →
          IsConj normalized B →
          isPermutationSimilar normalized B
