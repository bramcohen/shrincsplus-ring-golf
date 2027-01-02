import SignLogRetainedTopReads2752

/-! See SignLogRetainedTopStart2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

open HT3.Frames (addr leafNo)
open HT3.Launch.Layout (roundtrip modulus_ok)
variable {seed : BitVec 128} {ra sp : Word}

open LeafMark (triples)
open HT3Clear (TopStart)

theorem tripleAddress (bound : n < 412) (lt : k < 9) :
    (triples n + BitVec.ofNat 64 (8*k)).toNat = 0x80000 + 72*n + 8*k := by
  rw [triples,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem StaticCopy.tripleWord (copy : StaticCopy r v) (bound : n < 412) (lt : k < 9) :
    v.getMem (triples n + BitVec.ofNat 64 (8*k)) =
      r.getMem (triples n + BitVec.ofNat 64 (8*k)) := by
  have nat := tripleAddress bound lt
  refine mem_of_halves ⟨by omega,by omega⟩ ?_ ?_
  · apply copy.fields
    unfold FixedRead Valid
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,.inl (by omega)⟩
  · apply copy.fields
    unfold FixedRead Valid
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,.inl (by omega)⟩

theorem StaticCopy.treeZero (copy : StaticCopy r v) (boot : TopStart hash seed r) :
    v.getMem 0x2008 = 0 :=
  copy.tree.trans boot.tree

theorem StaticCopy.written (copy : StaticCopy r v) (boot : TopStart hash seed r)
    (bound : n < 412) : LeafAll.Written .sign hash v (n/12) (n%12) := by
  obtain ⟨s,t,done,_,saved⟩ := boot.builder
  obtain ⟨a,b,out,words⟩ := done.written n bound
  refine ⟨a,b,out,?_⟩
  intro k lt
  refine Eq.trans ?_ (words k lt)
  rw [show 12*(n/12)+n%12 = n by omega]
  have pos := tripleAddress bound lt
  exact (copy.tripleWord bound lt).trans (saved _ (by omega) (by omega))

#print axioms tripleAddress
#print axioms StaticCopy.tripleWord
#print axioms StaticCopy.treeZero
#print axioms StaticCopy.written
end Alias29.U2752.SignerLog.HT3Walk
end
