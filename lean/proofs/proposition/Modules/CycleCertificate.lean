import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Pi

open Matrix

namespace CycleCertificate

abbrev V := Fin 6

def index (i j : V) : Fin 15 :=
  (![![0,0,1,2,3,4], ![0,0,5,6,7,8], ![1,5,0,9,10,11],
    ![2,6,9,0,12,13], ![3,7,10,12,0,14], ![4,8,11,13,14,0]] :
    V → V → Fin 15) i j

def edgeAt (e : Fin 15) : V × V :=
  (![ (0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4),
      (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)] : Fin 15 → V × V) e

def adjacency (code : BitVec 15) : Matrix V V ℕ := fun i j =>
  if i = j then 0 else (code.getLsbD (index i j).val).toNat

theorem encode (bits : Fin 15 → Bool) :
    ∃ c : BitVec 15, ∀ i : Fin 15, c.getLsbD i.val = bits i := by
  have h := List.length_ofFn (f := bits)
  let c : BitVec 15 := (BitVec.ofBoolListLE (List.ofFn bits)).cast h
  refine ⟨c, fun i => ?_⟩
  have hi : i.val < (List.ofFn bits).length := h.symm ▸ i.isLt
  dsimp only [c]
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, ← List.getElem_eq_getD (h := hi)]
  exact List.getElem_ofFn hi

theorem edgeAt_index (i j : V) (h : i < j) : edgeAt (index i j) = (i, j) := by
  revert i j
  decide +kernel

theorem index_symm (i j : V) : index i j = index j i := by
  revert i j
  decide +kernel

def walkTwo (c : BitVec 15) : ℕ :=
  (adjacency c ^ 2).trace

def walkThree (c : BitVec 15) : ℕ :=
  (adjacency c ^ 3).trace

def walkFour (c : BitVec 15) : ℕ :=
  (adjacency c ^ 4).trace

def D : Matrix (Fin 3) (Fin 3) ℕ := !![1,1,0;0,1,1;1,0,1]

def cycle : Matrix V V ℕ :=
  !![0,0,0,1,1,0;0,0,0,0,1,1;0,0,0,1,0,1;
     1,0,1,0,0,0;1,1,0,0,0,0;0,1,1,0,0,0]

def certificateTable : Fin 60 → Nat × (V → V) :=
  ![(1880, ![0, 1, 2, 5, 3, 4]),
  (1940, ![0, 1, 2, 3, 5, 4]),
  (2776, ![0, 1, 2, 5, 4, 3]),
  (2956, ![0, 1, 2, 3, 4, 5]),
  (3284, ![0, 1, 2, 4, 5, 3]),
  (3404, ![0, 1, 2, 4, 3, 5]),
  (4920, ![0, 1, 5, 2, 3, 4]),
  (5010, ![0, 1, 3, 2, 5, 4]),
  (5428, ![0, 1, 5, 3, 2, 4]),
  (5458, ![0, 1, 3, 5, 2, 4]),
  (6264, ![0, 5, 1, 2, 3, 4]),
  (6324, ![0, 5, 1, 3, 2, 4]),
  (6474, ![0, 5, 3, 1, 4, 2]),
  (6534, ![0, 5, 3, 4, 1, 2]),
  (6801, ![0, 3, 1, 5, 2, 4]),
  (6921, ![0, 3, 5, 1, 4, 2]),
  (7249, ![0, 3, 1, 2, 5, 4]),
  (7429, ![0, 3, 5, 4, 1, 2]),
  (8888, ![0, 1, 5, 2, 4, 3]),
  (9098, ![0, 1, 3, 2, 4, 5]),
  (9336, ![0, 5, 1, 2, 4, 3]),
  (9426, ![0, 5, 3, 1, 2, 4]),
  (9516, ![0, 5, 1, 3, 4, 2]),
  (9606, ![0, 5, 3, 4, 2, 1]),
  (9873, ![0, 3, 5, 1, 2, 4]),
  (9993, ![0, 3, 1, 5, 4, 2]),
  (10412, ![0, 1, 5, 3, 4, 2]),
  (10442, ![0, 1, 3, 5, 4, 2]),
  (11337, ![0, 3, 1, 2, 4, 5]),
  (11397, ![0, 3, 5, 4, 2, 1]),
  (12466, ![0, 1, 4, 2, 5, 3]),
  (12586, ![0, 1, 4, 2, 3, 5]),
  (13361, ![0, 3, 2, 1, 5, 4]),
  (13571, ![0, 3, 4, 5, 1, 2]),
  (14377, ![0, 3, 2, 1, 4, 5]),
  (14467, ![0, 3, 4, 5, 2, 1]),
  (17076, ![0, 5, 1, 4, 2, 3]),
  (17106, ![0, 5, 3, 2, 1, 4]),
  (17196, ![0, 5, 1, 4, 3, 2]),
  (17226, ![0, 5, 3, 2, 4, 1]),
  (17524, ![0, 1, 5, 4, 2, 3]),
  (17734, ![0, 1, 3, 4, 2, 5]),
  (18001, ![0, 3, 5, 2, 1, 4]),
  (18181, ![0, 3, 1, 4, 5, 2]),
  (18540, ![0, 1, 5, 4, 3, 2]),
  (18630, ![0, 1, 3, 4, 5, 2]),
  (19017, ![0, 3, 5, 2, 4, 1]),
  (19077, ![0, 3, 1, 4, 2, 5]),
  (20594, ![0, 1, 4, 5, 2, 3]),
  (20774, ![0, 1, 4, 3, 2, 5]),
  (21041, ![0, 3, 2, 5, 1, 4]),
  (21251, ![0, 3, 4, 1, 5, 2]),
  (22565, ![0, 3, 2, 4, 1, 5]),
  (22595, ![0, 3, 4, 2, 5, 1]),
  (24682, ![0, 1, 4, 5, 3, 2]),
  (24742, ![0, 1, 4, 3, 5, 2]),
  (25129, ![0, 3, 2, 5, 4, 1]),
  (25219, ![0, 3, 4, 1, 2, 5]),
  (25637, ![0, 3, 2, 4, 5, 1]),
  (25667, ![0, 3, 4, 2, 1, 5])]

theorem certificate_correct (j : Fin 60) :
    Function.Injective (certificateTable j).2 ∧
      ∀ i k : V, adjacency (BitVec.ofNat 15 (certificateTable j).1) i k =
        cycle ((certificateTable j).2 i) ((certificateTable j).2 k) := by
  have hinj : ∀ (j : Fin 60) (i k : V),
      (certificateTable j).2 i = (certificateTable j).2 k → i = k := by
    decide +kernel
  have hadj : ∀ (j : Fin 60) (i k : V),
      Nat.beq (adjacency (BitVec.ofNat 15 (certificateTable j).1) i k)
        (cycle ((certificateTable j).2 i) ((certificateTable j).2 k)) = true := by
    decide +kernel
  refine ⟨?_, fun i k => Nat.eq_of_beq_eq_true (hadj j i k)⟩
  intro i k h
  exact hinj j i k h

def recorded (c : BitVec 15) : Prop :=
  ∃ j : Fin 60, (certificateTable j).1 = c.toNat

instance (c : BitVec 15) : Decidable (recorded c) := by
  unfold recorded
  infer_instance

end CycleCertificate
