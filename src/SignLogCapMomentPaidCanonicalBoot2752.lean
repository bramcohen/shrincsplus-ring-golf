import SignLogCapMomentSeedLive2752
import SignLogA5JointReturn2752
import SignLogIndexedBootReturned2752
import SignLogOwnerFront2752

/-! Boot provenance at the canonical keyed tree of a live cut.
See docs/reduction/SharedPaidCanonicalBoot2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree (Node)
open SignerLog (image sub)
open SignerLog.HT3Return (topCut top_blocks top_call top_path)
open SignerLog.HT3Clear (returnedPC dualTrace)
open SignerLog.Scan.TargetStages (OwnerStartup Started startup owner_startup)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

/-- The physical priced return is the same tree state selected by the keyed view. -/
theorem canonical_top_returned {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {p : Node × Node} (pick : evalWithAnswerFn (hashOf x) (topTree sk) = some p) :
    BootProof.Returned sk x.1 (hashOf x) p (treeK sk x) := by
  let h := hashOf x
  obtain ⟨_,_,d,front,seek,first,_,_⟩ := Top.Mem.SignerHeap.signer_seek sk x.1 h
  have sim := Top.Mem.SignerHeap.walk_status
    (top_blocks SignerLog.matched_blocks) (top_call SignerLog.top_call_code) seek
  obtain ⟨t,_,n,out,_,_,last⟩ :=
    top_path h SignerLog.code_length sim (fun _ _ _ result _ => result.pc)
  have path := first.trans last
  rw [← Top.Mem.SignerHeap.calls_root h sk] at path
  obtain ⟨topPrefix,_⟩ := top_return_prefix path.live path.observed path.trace
  obtain ⟨_,_,k,_,outV,budget,priced,_⟩ := BootProof.pricedReturn sk x.1 h
  have reference := (dualTrace priced).2.1
  have now := topPrefix.finish (.inl out.pc) (show d+n ≤ (d+n)+k by omega)
  have prior := reference.finish (.inl outV.2.1) (show k ≤ (d+n)+k by omega)
  have time : d+n = k := congrArg Prod.snd (now.symm.trans prior)
  have price : d+n ≤ 4416094483 := by omega
  have room : d+n ≤ CYCLE_LIMIT := by
    have : 4416094483 ≤ CYCLE_LIMIT := by decide
    omega
  have state : t = treeK sk x :=
    (congrArg Prod.fst (topPrefix.finish (.inl out.pc) room)).symm.trans (keyed_top_state sk x).symm
  obtain ⟨hit,pair,chosen,kept⟩ := out.toExit.success front pick
  obtain ⟨back,span⟩ := BootProof.top_of_front out.pc chosen kept
  rw [← state]
  exact BootProof.Returned.of_top_back back hit pair span price path.observed path.trace

/-- The canonical returned tree also supplies the two startup witnesses used by A5. -/
theorem canonical_paid_startup {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {i : ℕ} {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) i x = some j) :
    ∃ p, evalWithAnswerFn (hashOf x) (topTree sk) = some p ∧
      markK sk x = Signer.TopTokens.mark p ∧
      BootProof.Returned sk x.1 (hashOf x) p (treeK sk x) ∧
      OwnerStartup sk x.1 (hashOf x) ∧
      Started sk x.1 (hashOf x) (evalWithAnswerFn (hashOf x) (startup sk x.1)) := by
  obtain ⟨m,g⟩ := x
  obtain ⟨p,pick⟩ := live_root_selected sk m (treeK sk) (markK sk) i j g live
  let x : Sample D := (m,g)
  have ret := canonical_top_returned sk x pick
  have mark : markK sk x = Signer.TopTokens.mark p := by rw [markK_eq, pick]
  obtain ⟨frame,room,common,span⟩ := ret.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := LogCap.boot_before_scan frame.pc (by omega)
  obtain ⟨_,_,calls⟩ := LogCap.startup_first frame.pc limit
    (by rw [same]; exact frame.state) (by rw [same]; exact frame.counter)
    (by rw [same]; exact frame.paid)
  exact ⟨p,pick,mark,ret,owner_startup frame room span,⟨by rw [calls]; exact common,rfl⟩⟩

#print axioms canonical_top_returned
#print axioms canonical_paid_startup

end Alias29.U2752.LogCap.Price
