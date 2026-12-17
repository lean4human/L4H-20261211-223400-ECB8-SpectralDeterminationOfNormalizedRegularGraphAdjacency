import Target
import CycleEnumeration
import WeightedCycle

open Matrix CycleCertificate WeightedCycle

private theorem conjugate_trace {A H : Matrix V V ℝ} (hc : IsConj A H) :
    A.trace = H.trace := by
  obtain ⟨u, h⟩ := hc
  change u.val * A = H * u.val at h
  have heq : u.val * A * (u⁻¹).val = H := by
    rw [h, mul_assoc, Units.mul_inv, mul_one]
  rw [← heq, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

private theorem trace_natural {A H : Matrix V V ℕ} (n : ℕ)
    (hc : IsConj (A.map (Nat.castRingHom ℝ)) (H.map (Nat.castRingHom ℝ))) :
    (A ^ n).trace = (H ^ n).trace := by
  have h := conjugate_trace (hc.pow n)
  rw [← Matrix.map_pow, ← Matrix.map_pow] at h
  rw [← AddMonoidHom.map_trace (Nat.castRingHom ℝ),
    ← AddMonoidHom.map_trace (Nat.castRingHom ℝ)] at h
  exact Nat.cast_injective (R := ℝ) h

private theorem encoded_adjacency (H : Matrix V V ℝ) (hsymm : H.IsSymm)
    (hdiag : ∀ i, H i i = 0) (h01 : ∀ i j, H i j = 0 ∨ H i j = 1) :
    ∃ c : BitVec 15, (adjacency c).map (Nat.castRingHom ℝ) = H := by
  classical
  obtain ⟨c, hb⟩ := encode (fun e => decide (H (edgeAt e).1 (edgeAt e).2 = 1))
  refine ⟨c, Matrix.ext fun i j => ?_⟩
  change ((adjacency c i j : ℕ) : ℝ) = H i j
  by_cases hij : i = j
  · simp [adjacency, hij, hdiag]
  have hedge : H (edgeAt (index i j)).1 (edgeAt (index i j)).2 = H i j := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [edgeAt_index i j h]
    · rw [index_symm, edgeAt_index j i h]
      exact congrFun (congrFun hsymm.eq i) j
  rw [adjacency, ite_eq_right hij, hb, hedge]
  rcases h01 i j with h | h <;> norm_num [h]

private theorem ordinary_determination (H : Matrix V V ℝ) (hsymm : H.IsSymm)
    (hdiag : ∀ i, H i i = 0) (h01 : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hc : IsConj realAdjacency H) :
    ∃ σ : Equiv.Perm V, H = (σ.permMatrix ℝ).transpose * realAdjacency * σ.permMatrix ℝ := by
  obtain ⟨c, hH⟩ := encoded_adjacency H hsymm hdiag h01
  have hc' : IsConj (cycle.map (Nat.castRingHom ℝ)) ((adjacency c).map (Nat.castRingHom ℝ)) := by
    rwa [hH]
  have h₂ : walkTwo c = 12 :=
    (trace_natural 2 hc').symm.trans (by decide +kernel)
  have h₃ : walkThree c = 0 :=
    (trace_natural 3 hc').symm.trans (by decide +kernel)
  have h₄ : walkFour c = 36 :=
    (trace_natural 4 hc').symm.trans (by decide +kernel)
  obtain ⟨j, hj⟩ := CycleEnumeration.covers c ⟨fun i => by
    rw [CycleDegrees.deg_two c h₂ h₄ i]
    decide, h₃⟩
  obtain ⟨hinj, hentries⟩ := certificate_correct j
  let σ : Equiv.Perm V := Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hcj : BitVec.ofNat 15 (certificateTable j).1 = c := by
    rw [hj]
    simp
  refine ⟨σ.symm, Matrix.ext fun i k => ?_⟩
  rw [permutation_apply, ← hH]
  rw [hcj] at hentries
  exact congrArg (fun x : ℕ => (x : ℝ)) (hentries i k)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h₁ := h 6 2 (by decide) (by decide) realAdjacency
    ⟨realAdjacency_symm, realAdjacency_loop, realAdjacency_entry⟩ realAdjacency_row
    (fun H hH hc => ordinary_determination H hH.1 hH.2.1 hH.2.2 hc)
  obtain ⟨σ, hσ⟩ := h₁.2 weighted ⟨weighted_stochastic, weighted_symm⟩ weighted_conj
  exact weighted_not_permutation σ hσ
