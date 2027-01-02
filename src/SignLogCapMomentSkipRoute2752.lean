import SignLogCapIssueRoute2752
import SignLogCapVisit2752
import SignLogCapMomentScanBoundary2752
import SignLogCapMomentReach2752

/-! SkipFirstReturn2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (TFixed atHash reply)

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

theorem skip_route {entry tr s : MachineState} {h : Hash} {mk : Mark}
    {fs : History Place} {i j : ℕ} (d : ScanAt entry tr h mk fs i j s)
    (skip : Uniform2752.PhysSelect.kind mk fs (h (SaltWire.index entry h i)) = .skip) :
    FixedSegment image h (Ready entry tr h mk (i+1) j) s 1 (425+3) := by
  have none : Uniform2752.GiveUp.Phys.selectPhys mk fs (h (SaltWire.index entry h i)) =
      Option.none := (SignerLog.History.kind_skip _ _ _).mp skip
  obtain ⟨_,c,_,tail,le,out⟩ := SignerLog.CapIssue.dispatch d
  rcases out with stop | ⟨p,picked,_⟩
  · obtain ⟨prep,at',one,_⟩ := LogCap.call d
    have hq : TFixed image h (Cut (Ready entry tr h mk) (i+1) j) (atHash s)
        [SaltWire.index entry h i] ((SaltWire.index entry h i).blocks + 0) (c+0) :=
      .hash at' (.steps tail (.next stop))
    rw [one] at hq
    have segment : FixedSegment image h (Cut (Ready entry tr h mk) (i+1) j) s 1 425 :=
      (FixedSegment.steps prep hq.toFixed).weaken (by decide) (by omega)
    refine segment.bind (b' := 0) (o' := 3) ?_
    rintro t (ok | ⟨_,pc⟩)
    · exact (FixedSegment.next ok).weaken le_rfl (by decide)
    · exact (reject SignerLog.Scan.exit_at' h t pc).bind (b' := 0) (o' := 0)
        (fun _ no => no.elim)
  · rw [none] at picked
    cases picked

theorem skip_endpoint {i : ℕ} {j : Level} {x : Sample D}
    (hl : liveAt sub sk tree mark i x = some j)
    (hk : kindAt sub sk tree mark i x = .skip) :
    let n := cutTime sub sk (readyOf sub sk tree mark) i x
    ∃ u, n < u ∧ runBlocks sub sk x u ≤ runBlocks sub sk x n + 1 ∧
      ((runOpen sub sk x u ∧ readyOf sub sk tree mark x (i+1) j.val (runState sub sk x u)) ∨
        ¬ runOpen sub sk x u) := by
  intro n
  have now : runOpen sub sk x n :=
    (trace_cut_ready sub sk (readyOf sub sk tree mark) i x j hl).2.1
  have d := fsAt_scanAt sub sk tree mark hl
  have skip : physKind sub sk tree mark i x = .skip := by
    unfold kindAt at hk
    cases e : physKind sub sk tree mark i x <;> rw [e] at hk <;> first | rfl | cases hk
  have seg := skip_route d skip
  obtain ⟨k,hb,last⟩ := FixedSegment.reach_after (image := image) (h := hashOf x)
    (n := n) (z := entryOf sub sk x) now seg
  refine ⟨n+k,?_,hb,last⟩
  cases k with
  | succ k => omega
  | zero =>
    exfalso
    rcases last with ⟨_,⟨_,other⟩⟩ | closed
    · have eq : BitVec.ofNat 64 i = BitVec.ofNat 64 (i+1) := d.ix.symm.trans other.ix
      have hi : i + 2^21 * j.val < 2^25 := d.live.2
      have bad := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)] at bad
      omega
    · exact closed now

#print axioms skip_route
#print axioms skip_endpoint

end
end Alias29.U2752.LogCap.Price
