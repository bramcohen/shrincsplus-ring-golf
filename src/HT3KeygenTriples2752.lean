import HT3KeygenGroups
import HT3Coeff2752

/-! From the concrete keygen input to the 412 installed triples of
the ideal leaf walk, with exact interpreter costs. -/

namespace Alias29.U2752.Keygen.HT3Triple
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree
open LeafMark
open Signer
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

variable {t : MachineState} {f : Nat} {h : Hash}

open Alias29.Images.Tree (seed128)
attribute [local irreducible] Top.leaves
variable {ra sp : Word} {sk : SecretKey}

/-- At packet setup, an arbitrary indexed triple in memory is the
one in the same position in the scan input list. -/
theorem triples (q : LeafAll.AtPorts .keygen h (seed128 sk) ra sp t)
    (hf : f < 412) : HT3Marks.Triple t f
      ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD f (0,0,0)) := by
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by
    rw [(Top.leaves_shape h sk).1]
    exact hf
  refine HT3Coeff.triple_get lt ?_
  rw [HT3Coeff.leaf_eq _ _ hf]
  exact at_ports q hf

/-- Includes the loader, all 35 groups and the nine instructions
of packet setup in the caller. -/
theorem keygen (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ t, Runs .keygen h s t 29215308 87035337 380723 ∧
      LeafAll.AtPorts .keygen h (seed128 sk) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧
      ∀ f < 412, HT3Marks.Triple t f
        ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD f (0,0,0)) := by
  intro s
  obtain ⟨t,run,q⟩ := LeafAll.keygen sg vf sk h
  refine ⟨t,run,q,?_⟩
  intro i hi
  exact triples (sk := sk) (t := t) (f := i) q hi

#print axioms triples
#print axioms keygen
end Alias29.U2752.Keygen.HT3Triple
