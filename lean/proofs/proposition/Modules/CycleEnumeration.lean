import CycleDegrees
import Mathlib.Tactic.FinCases

open CycleCertificate CycleDegrees

namespace CycleEnumeration

private def lowerMasks : Fin 52 → ℕ :=
  ![35, 37, 41, 49, 67, 69, 73, 81, 102, 106,
    108, 114, 116, 120, 131, 133, 137, 145, 166, 170,
    172, 178, 180, 184, 198, 202, 204, 210, 212, 216,
    259, 261, 265, 273, 294, 298, 300, 306, 308, 312,
    326, 330, 332, 338, 340, 344, 390, 394, 396, 402,
    404, 408]

private theorem lower_bit (c : BitVec 15) (i : ℕ) (hi : i < 9) :
    (BitVec.ofNat 15 (c.toNat % 512)).getLsbD i = c.getLsbD i := by
  have hc : BitVec.ofNat 15 c.toNat = c := by simp
  conv_rhs => rw [← hc]
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  change (decide (i < 15) && (c.toNat % 2 ^ 9).testBit i) =
    (decide (i < 15) && c.toNat.testBit i)
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

private theorem low_degree (c : BitVec 15) (i : V) (hi : i.val < 2) :
    degree (BitVec.ofNat 15 (c.toNat % 512)) i = degree c i := by
  unfold degree
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : i = j
  · simp [adjacency, eq]
  · simp only [adjacency, ite_eq_right eq]
    rw [lower_bit]
    have bound : ∀ i j : V, i.val < 2 → (index i j).val < 9 := by decide +kernel
    exact bound i j hi

private def rowCheck (m : Fin 512) : Prop :=
  Nat.beq (degree (BitVec.ofNat 15 m.val) 0) 2 = true ∧
  Nat.beq (degree (BitVec.ofNat 15 m.val) 1) 2 = true

private theorem recorded_lower :
    ∀ m : Fin 512, rowCheck m → ∃ j : Fin 52, lowerMasks j = m.val := by
  unfold rowCheck
  decide +kernel

private def block (j : Fin 52) : Prop :=
  ∀ high : Fin 64,
    passes (BitVec.ofNat 15 (high.val * 512 + lowerMasks j)) →
    recorded (BitVec.ofNat 15 (high.val * 512 + lowerMasks j))

private theorem block0 : block 0 := by unfold block; decide +kernel
private theorem block1 : block 1 := by unfold block; decide +kernel
private theorem block2 : block 2 := by unfold block; decide +kernel
private theorem block3 : block 3 := by unfold block; decide +kernel
private theorem block4 : block 4 := by unfold block; decide +kernel
private theorem block5 : block 5 := by unfold block; decide +kernel
private theorem block6 : block 6 := by unfold block; decide +kernel
private theorem block7 : block 7 := by unfold block; decide +kernel
private theorem block8 : block 8 := by unfold block; decide +kernel
private theorem block9 : block 9 := by unfold block; decide +kernel
private theorem block10 : block 10 := by unfold block; decide +kernel
private theorem block11 : block 11 := by unfold block; decide +kernel
private theorem block12 : block 12 := by unfold block; decide +kernel
private theorem block13 : block 13 := by unfold block; decide +kernel
private theorem block14 : block 14 := by unfold block; decide +kernel
private theorem block15 : block 15 := by unfold block; decide +kernel
private theorem block16 : block 16 := by unfold block; decide +kernel
private theorem block17 : block 17 := by unfold block; decide +kernel
private theorem block18 : block 18 := by unfold block; decide +kernel
private theorem block19 : block 19 := by unfold block; decide +kernel
private theorem block20 : block 20 := by unfold block; decide +kernel
private theorem block21 : block 21 := by unfold block; decide +kernel
private theorem block22 : block 22 := by unfold block; decide +kernel
private theorem block23 : block 23 := by unfold block; decide +kernel
private theorem block24 : block 24 := by unfold block; decide +kernel
private theorem block25 : block 25 := by unfold block; decide +kernel
private theorem block26 : block 26 := by unfold block; decide +kernel
private theorem block27 : block 27 := by unfold block; decide +kernel
private theorem block28 : block 28 := by unfold block; decide +kernel
private theorem block29 : block 29 := by unfold block; decide +kernel
private theorem block30 : block 30 := by unfold block; decide +kernel
private theorem block31 : block 31 := by unfold block; decide +kernel
private theorem block32 : block 32 := by unfold block; decide +kernel
private theorem block33 : block 33 := by unfold block; decide +kernel
private theorem block34 : block 34 := by unfold block; decide +kernel
private theorem block35 : block 35 := by unfold block; decide +kernel
private theorem block36 : block 36 := by unfold block; decide +kernel
private theorem block37 : block 37 := by unfold block; decide +kernel
private theorem block38 : block 38 := by unfold block; decide +kernel
private theorem block39 : block 39 := by unfold block; decide +kernel
private theorem block40 : block 40 := by unfold block; decide +kernel
private theorem block41 : block 41 := by unfold block; decide +kernel
private theorem block42 : block 42 := by unfold block; decide +kernel
private theorem block43 : block 43 := by unfold block; decide +kernel
private theorem block44 : block 44 := by unfold block; decide +kernel
private theorem block45 : block 45 := by unfold block; decide +kernel
private theorem block46 : block 46 := by unfold block; decide +kernel
private theorem block47 : block 47 := by unfold block; decide +kernel
private theorem block48 : block 48 := by unfold block; decide +kernel
private theorem block49 : block 49 := by unfold block; decide +kernel
private theorem block50 : block 50 := by unfold block; decide +kernel
private theorem block51 : block 51 := by unfold block; decide +kernel

private theorem all_blocks (j : Fin 52) : block j := by
  fin_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51

theorem covers (c : BitVec 15) (h : passes c) : recorded c := by
  let m : Fin 512 := ⟨c.toNat % 512, Nat.mod_lt _ (by decide)⟩
  have rows : rowCheck m := by
    change Nat.beq (degree (BitVec.ofNat 15 (c.toNat % 512)) 0) 2 = true ∧
      Nat.beq (degree (BitVec.ofNat 15 (c.toNat % 512)) 1) 2 = true
    rw [low_degree c 0 (by decide), low_degree c 1 (by decide)]
    exact ⟨h.1 0, h.1 1⟩
  obtain ⟨j, hj⟩ := recorded_lower m rows
  let hi : Fin 64 := ⟨c.toNat / 512, by
    have hc := c.isLt
    change c.toNat < 32768 at hc
    omega⟩
  have eq : BitVec.ofNat 15 (hi.val * 512 + lowerMasks j) = c := by
    rw [hj, show hi.val * 512 + m.val = c.toNat by dsimp [hi, m]; omega]
    simp
  have cert := all_blocks j hi
  rw [eq] at cert
  exact cert h

end CycleEnumeration
