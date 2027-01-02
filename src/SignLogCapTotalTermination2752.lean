import SignLogCapRows2752
import SignLogCapPaidWitness2752
import SignLogCapEntry2752
import SignLogCapAssembly2752
import SignLogCapMeterPrice2752
import SignLogCapLowerSupply2752
import SignLogCapWalkEntry2752

namespace Alias29.U2752.LogCap.Reserve
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open SignLoop (Prices Plan)
def plan : Plan where
  blocks := ⟨609052,1,8924590,0⟩
  ordinary := ⟨7300043125,425,2773897842,1000000⟩

theorem bounds (i j : ℕ) (live : Active i j) (p : Prices)
    (row : p = plan.blocks ∨ p = plan.ordinary) :
    p.scan ≤ budget p i j ∧
    budget p (i+1) j ≤ budget p i j - p.scan ∧
    p.attempt + budget p (i+1) (j+1) ≤ budget p i j - p.scan := by
  unfold budget
  rw [if_pos live]
  unfold Active at *
  rcases row with rfl | rfl <;> dsimp only [plan] <;> split_ifs <;> omega

structure Loop (im : Image) (h : Hash) (ready pay : Index) : Prop where
  active : ∀ i j t, ready i j t → Active i j
  paying : ∀ i j t, pay i j t → Active i j
  scan : ∀ i j t, ready i j t →
    FixedSegment im h (fun u => Cut ready (i+1) j u ∨ pay i j u) t 1 425
  paid : ∀ i j t, pay i j t → Rows im h (Cut ready (i+1) (j+1)) t
  reject : ∀ t : MachineState, t.pc = 0x136c → FixedSegment im h Done t 0 3

def Local (s : Submission) (h : Hash) (x : Input s.sizes .sign) : Prop :=
  ∃ ready pay : Index,
    FixedSegment (s.image .sign) h (ready 0 0) (initialState s .sign x) 609052 7300043125 ∧
    Loop (s.image .sign) h ready pay

variable {im : Image} {h : Hash} {ready pay : Index}

theorem Loop.close (loop : Loop im h ready pay) (n i j : ℕ) (t : MachineState)
    (left : 2^25 - i = n) (cut : Cut ready i j t) :
    FixedSegment im h Done t (budget plan.blocks i j) (budget plan.ordinary i j) :=
  close_plan plan (fun i j a => bounds i j a plan.blocks (.inl rfl))
    (fun i j a => bounds i j a plan.ordinary (.inr rfl)) (by decide) (by decide)
    loop.active loop.scan (fun i j u hit => (loop.paid i j u hit).exact_cost) loop.reject n i j t left cut

variable {s : Submission} {x : Input s.sizes .sign}

theorem Local.close (paths : Local s h x) :
    FixedSegment (s.image .sign) h Done (initialState s .sign x)
      (plan.blocks.total (2^22) 15) (plan.ordinary.total (2^22) 15) := by
  obtain ⟨ready,pay,entry,loop⟩ := paths
  exact entry.bind fun t ht => loop.close (2^25) 0 0 t rfl (.inl ht)

theorem totals :
    plan.blocks.total (2^22) 15 = 138672206 ∧ plan.ordinary.total (2^22) 15 = 50692089955 ∧
    plan.cycles (2^22) 15 = 68719476735 ∧ plan.cycles (2^22) 15 < CYCLE_LIMIT := by
  decide +kernel

theorem Local.run (paths : Local s h x) :
    let r := evalWithAnswerFn h (s.run .sign x)
    r.compressions ≤ 138672206 ∧ r.cycles ≤ 68719476735 :=
  run_seg 50692089955 (by rw [← totals.1, ← totals.2.1]; exact paths.close) (by decide)

theorem Local.terminates (paths : Local s h x) :
    (evalWithAnswerFn h (s.run .sign x)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt paths.run.2 totals.2.2.2
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
variable {x : ShrincsGolf.Input sub.sizes .sign} {tree : MachineState}
    {h : Hash} {mark : Mark}

theorem entry_with_reserve
    (top : FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 7299987591) :
    FixedSegment image h (Ready (initialState sub .sign x) tree h mark 0 0)
      (initialState sub .sign x) 609052 7300043125 := by
  have code : CodeAt image 0x1000 Signer.Entry.callCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have run : Steps image (initialState sub .sign x) 4 4
      (Signer.Entry.treeState (initialState sub .sign x)) :=
    symRun_sound Signer.Entry.setup code _ (initialState_pc _ _ _) True.intro
  have tail := top.bind (final := Ready (initialState sub .sign x) tree h mark 0 0)
    (b' := 1) (o' := 55530) fun _ d => top_exit (x := x) h d
  exact (FixedSegment.steps run tail).weaken (by decide) (by decide)



def Witness (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  let z := initialState sub .sign x
  ∃ tree mark, FixedSegment image h (PackedTopBack z tree mark)
      (Signer.Entry.treeState z) 609051 7299987591 ∧
    (∀ i j l, CountedSupply z tree h mark i j l) ∧
    (∀ i j, OwnerWithDecode z tree h mark i j)

theorem Witness.local_run (proof : Witness h x) : Local sub h x := by
  obtain ⟨tree,mark,top,parts,owner⟩ := proof
  refine ⟨Ready (initialState sub .sign x) tree h mark,
    Pay (initialState sub .sign x) tree h mark,entry_with_reserve (x := x) top,
    fun _ _ _ r => Ready.active r,fun _ _ _ p => Pay.active p,?_,?_,reject installed.exit h⟩
  · intro i j t r
    exact scan installed.back r
  · intro i j t p
    exact Pay.rows_with_decode x rfl p (parts i j) (owner i j)

theorem termination_of_witness {A : Type} (key : KeyEvidence images2752 A)
    (paths : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Witness h x) : sub.Termination :=
  sub.termination_of_cases
    (Keygen.total_and_terminates (fun sk => SignerLog.key_local (key.path sk)) key.fits).2
    (fun h x => (paths h x).local_run.terminates) verify_terminates
end

section
open ShrincsGolf RiscvZkvm.Rv64
open SignerLog (image sub)
def WalkAtTop (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  ∀ tree mark, FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 7299987591 →
    ∀ i j, OwnerStart.Walk (initialState sub .sign x) tree h mark i j


theorem witness_of_walk (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign)
    (walk : WalkAtTop h x) : Witness h x := by
  obtain ⟨tree, mark, top⟩ := BootProof.packed_metered x.1 x.2 h
  refine ⟨tree, mark, top, fun i j l => ?_, fun i j => ?_⟩
  · exact SignerLog.Scan.Offers.lower_supply _ tree h mark i j l
  · exact OwnerStart.owner (walk tree mark top i j)


theorem termination_of_walk {A : Type} (key : KeyEvidence images2752 A)
    (walk : ∀ h x, WalkAtTop h x) : sub.Termination :=
  termination_of_witness key fun h x => witness_of_walk h x (walk h x)
end

end Alias29.U2752.LogCap.Reserve
