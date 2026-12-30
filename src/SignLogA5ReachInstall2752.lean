import SignLogA5Seek2752
import SignLogCapIssueExtra2752
import SignLogCapPaidWitness2752
import SignSaltPath

/-! One physical installation for both owner obligations. See A5Reach2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Attached.Route (Ring height SameSalt)
open SignerLog.Scan.TargetStages (SearchStart metadata_run)
open SignerLog.Scan.TargetStages.Retry.A5 (FreshCounters seekHeaders)
open SignerLog.Scan.TargetStages.RowWindow (Charge)
open RingRows.LogCharge (initial descend blocks_price after_rows price_bound)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
attribute [local irreducible] RingRows.price

structure FirstSeek (p : Place) (R A : MachineState) : Prop where
  start : SearchStart (height p) R A
  keep : ExtraKeep R A
  fresh : FreshCounters A
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) A
  salt : SameSalt R A
  pad : A.getMem 0x70010 = R.getMem 0x70010

variable {R A old d z tree : MachineState} {p : Place} {n k i j : ℕ}
    {fs : History Place} {mark : Mark} {h : Hash}

theorem firstSeek (h : Hash) (ring : Ring extra old d p n k R) :
    ∃ A, Charge h R A 807293 32881286 ∧ FirstSeek p R A := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨v,k',pre⟩ := metadata_run ring.pc h
  have init := initial pre.data ring.base (congrArg BitVec.toNat ring.height) lo hi
  obtain ⟨u,rows,here,out,frame⟩ := descend h 44 (by decide) init pre.data.entry
  rw [blocks_price pre.data ring.parameters.caps 44 le_rfl] at rows
  obtain ⟨t,run,clear,copy⟩ := after_rows h lo hi pre rows here out frame
  have keep := RingRows.Twin.rows_extra pre frame copy hi
  obtain ⟨a,last,start,_,ex,fresh,hdr,_⟩ :=
    seekHeaders (d := height p) h ring.parameters clear
  have bill := run.trans last
  have bound := price_bound lo hi
  refine ⟨a,⟨?_,?_⟩,start,keep.trans ?_,fresh,hdr,⟨?_,?_⟩,?_⟩
  · exact fun post ok => (bill.segment post ok).weaken bound le_rfl
  · obtain ⟨len,path,le⟩ := bill.prefixRun
    exact ⟨len,path,by omega⟩
  · intro q hq
    have := hq.bounds
    apply ex
    omega
  · exact start.storage _ (.inr (.inl (by decide)))
  · exact start.storage _ (.inr (.inl (by decide)))
  · exact start.storage _ (.inr (.inl (by decide)))

theorem FirstSeek.frame (a : FirstSeek p R A) (scan : ScanAt z tree h mark fs i j old)
    (ring : Ring extra old d p (2^25-(i+1)) (26-(j+1)) R) (tab : Tables R) :
    OwnerFrame z tree h mark fs i j p A :=
  install_frame (ring_frame scan ring tab) a.start a.keep

#print axioms firstSeek
#print axioms FirstSeek.frame
end Alias29.U2752.LogCap
