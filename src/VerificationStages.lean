import VerificationWholeRun
namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery)
namespace VerifyPlan
def candidate : VerifyPlan :=
 ⟨fun i => [435,396,434,397].getD i 0, maskBit 6⟩
theorem candidate_counts :
 candidate.digitSum = 1662 ∧ candidate.singles = 2 ∧ candidate.blocks = 2257 ∧
 (∀ i, candidate.leaf i = if i = 0 ∨ i = 3 then 1 else 2) := by decide +kernel
def depth (i : Fin 4) (shallow : Nat) := Cycles.h i.val + 1 - shallow
end VerifyPlan
namespace VerifyStages
abbrev Boundary := MachineState → Prop
structure Stage (image : Image) (pre post : Boundary) (limit : Nat) where
 blocks : Nat
 ordinary : Nat
 fits : blocks ≤ limit
 run : ∀ s, pre s → Segment image post s blocks ordinary
variable {image : Image} {p : VerifyPlan} {i : Fin 4} {shallow col row : Nat}
 {A B C D : Boundary} {b o : Nat}
namespace Stage
end Stage
structure Layer (image : Image) (p : VerifyPlan) (i : Fin 4) (shallow : Nat)
  (pre post : Boundary) where
 afterChains : Boundary
 afterLeaf : Boundary
 chains : Stage image pre afterChains (p.digits i)
 leaf : Stage image afterChains afterLeaf (p.leaf i)
 path : Stage image afterLeaf post (VerifyPlan.depth i shallow)
structure Tail (image : Image) (p : VerifyPlan) (col row : Nat) (pre : Boundary) where
 afterRing : Boundary
 afterRoot : Boundary
 after0 : Boundary
 after1 : Boundary
 after2 : Boundary
 after3 : Boundary
 ring : Stage image pre afterRing Cycles.ring
 root : Stage image afterRing afterRoot (VerifyPlan.root col row)
 ht0 : Layer image p 0 0 afterRoot after0
 ht1 : Layer image p 1 (VerifyPlan.short 1 col) after0 after1
 ht2 : Layer image p 2 0 after1 after2
 ht3 : Layer image p 3 (VerifyPlan.short 3 row) after2 after3
 finish : Stage image after3 (fun _ => False) 3
namespace Tail
variable (x : Tail image p col row A)
end Tail
#print axioms VerifyPlan.candidate_counts
end VerifyStages
end Alias29.U2752
