import SignLogRingBytes2752
import SignLogPathPrefix2752
import SignRingRows2752

/-! Match the metadata loop in the failure-log image with separate
prefix lengths and shared row charges. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Stores.RingMeta (Ordinary SameInputs SameRows to_ordinary)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t u v : MachineState} {h : Hash} {d k : ℕ}

structure Metadata (h : Hash) (s u : MachineState) (n : ℕ) : Prop where
  steps : Steps image s n n u
  prefixRun : Prefix image h ownerStop s u n
  bound : n ≤ 993
  data : Ordinary s u

theorem metadata_run_with_floor (pc : s.pc = 0x69cc) (h : Hash) :
    ∃ t n, Metadata h s t n ∧ 901 ≤ n := by
  obtain ⟨t,n,run,lo,hi,data⟩ := to_ordinary pc
  have start : Direct.inside revealWindows s.pc := by rw [pc]; decide
  have go : ¬ ownerStop s := by unfold ownerStop; rw [pc]; decide
  exact ⟨t,n,⟨Direct.transport reveal_valid start run,
    PathWindow.reveal_prefix (fun v => PathWindow.avoid_owner (s := v)) start go run,hi,data⟩,lo⟩

theorem metadata_run (pc : s.pc = 0x69cc) (h : Hash) : ∃ t n, Metadata h s t n := by
  obtain ⟨t,n,run,_⟩ := metadata_run_with_floor pc h
  exact ⟨t,n,run⟩

#print axioms metadata_run_with_floor

theorem metadata_segment (pc : s.pc = 0x69cc) (h : Hash) :
    FixedSegment image h (fun t => Ordinary s t) s 0 993 := by
  obtain ⟨t,n,run⟩ := metadata_run pc h
  have stop : FixedSegment image h (fun x => Ordinary s x) t 0 0 := .next run.data
  exact (FixedSegment.steps run.steps stop).weaken le_rfl run.bound

theorem same_degree (rows : SameRows u v) (j : ℕ) (lim : j < 46) :
    RingRows.degree v j = RingRows.degree u j := by
  unfold RingRows.degree
  split
  · rfl
  · exact congrArg BitVec.toNat (rows j lim 5 (by decide))

theorem same_blocks (rows : SameRows u v) (d k : ℕ) (lim : k ≤ 44) :
    RingRows.blocks v d k = RingRows.blocks u d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RingRows.blocks,RingRows.blocks,same_degree rows (k+2) (by omega),ih (by omega)]

theorem metadata_pair (left : s.pc = 0x69cc) (right : t.pc = 0x69cc)
    (eq : SameInputs s t) (h : Hash) :
    ∃ u v i j, Metadata h s u i ∧ Metadata h t v j ∧
      v.getMem 4096 = u.getMem 4096 ∧ SameRows u v ∧
      ∀ d, RingRows.blocks v d 44 = RingRows.blocks u d 44 := by
  obtain ⟨u,i,a⟩ := metadata_run left h
  obtain ⟨v,j,b⟩ := metadata_run right h
  obtain ⟨head,rows⟩ := eq.ordinary a.data b.data
  exact ⟨u,v,i,j,a,b,head,rows,fun d => same_blocks rows d 44 le_rfl⟩

#print axioms metadata_run
#print axioms metadata_segment
#print axioms same_degree
#print axioms same_blocks
#print axioms metadata_pair
end Alias29.U2752.SignerLog.Scan.TargetStages
