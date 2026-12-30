import SignLogCapPaidWitness2752
import SignLogCapEntry2752
import SignLogCapAssembly2752

/-! Larger HT3 entry price and direct Local assembly.
See docs/reduction/LogCapWitness2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {x : ShrincsGolf.Input sub.sizes .sign} {tree : MachineState}
    {h : Hash} {mark : Mark}

theorem entry_at_cover_price
    (top : FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 4408522852) :
    FixedSegment image h (Ready (initialState sub .sign x) tree h mark 0 0)
      (initialState sub .sign x) 650000 4415500000 := by
  have code : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run : Steps image (initialState sub .sign x) 4 4
      (Signer.Entry.treeState (initialState sub .sign x)) :=
    symRun_sound Signer.Entry.setup code _ (initialState_pc _ _ _) True.intro
  have tail := top.bind (final := Ready (initialState sub .sign x) tree h mark 0 0)
    (b' := 1) (o' := 55530) fun _ d => top_exit (x := x) h d
  exact (FixedSegment.steps run tail).weaken (by decide) (by decide)

/-- The top return, lower reports and owner continuation all use one hash.
    No extra entry, scan, paid launch or retry hypotheses are required. -/
def Witness (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  let z := initialState sub .sign x
  ∃ tree mark, FixedSegment image h (PackedTopBack z tree mark)
      (Signer.Entry.treeState z) 609051 4408522852 ∧
    (∀ i j l, CountedSupply z tree h mark i j l) ∧
    (∀ i j, OwnerWithDecode z tree h mark i j)

theorem Witness.local_run (proof : Witness h x) : Local sub h x := by
  obtain ⟨tree,mark,top,parts,owner⟩ := proof
  refine ⟨Ready (initialState sub .sign x) tree h mark,
    Pay (initialState sub .sign x) tree h mark,entry_at_cover_price (x := x) top,
    fun _ _ _ r => Ready.active r,fun _ _ _ p => Pay.active p,?_,?_,reject installed.exit h⟩
  · intro i j t r
    exact (scan installed.back r).weaken le_rfl (by decide)
  · intro i j t p
    exact (Pay.rows_with_decode x rfl p (parts i j) (owner i j)).paid

theorem termination_of_witness {A : Type} (key : KeyEvidence images2752 A)
    (paths : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Witness h x) : sub.Termination :=
  evidence_termination key fun h x => (paths h x).local_run

#print axioms entry_at_cover_price
#print axioms Witness.local_run
#print axioms termination_of_witness
end Alias29.U2752.LogCap
git grep -n 'def Witness\|structure Witness\|theorem termination_of_witness' -- 'src/SignLogCap*.lean'|head
git grep -n 'CodeAt image 0x1000 Signer.Entry.callCode' -- 'src/*lean'|head -5
date -u