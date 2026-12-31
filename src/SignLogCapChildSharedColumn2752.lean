import SignLogCapChildSharedChain2752
import SignLogCapChildSharedBegin2752
import SignLogCapChildRingSave2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

structure Advanced (h : Hash) (d j i n : Nat) (s t : MachineState) : Prop where
  run : SharedRun h s t (1+n) (70+37*n)
  done : t.pc = if i+1 < width d j then pc 91 else pc 209
  site : Site d j (i+1) n t
  frame : Frame s t
  keep : Preserved s t
  want : t.getReg .x29 = s.getReg .x29
  tag : t.getReg .x31 = s.getReg .x31
  rad : t.getReg .x3 = 131
  sibling : ∀ k, k ≤ n → w (Base i j+256*k) = s.getReg .x29 → Stored t (j+1)
  guard : ∀ k, k ≤ n → w (Base i j+256*k) = s.getReg .x31 → Stored t 0

theorem column (h : Hash) (hdr : Tagged s) (low : 2 ≤ j) (l : Site d j i n s) (x : s.pc = pc 91)
    (ok : StartOK s j) (hi : i < width d j) (hj : j ≤ 45) :
    ∃ t, Advanced h d j i n s t := by
  obtain ⟨a,beg⟩ := beginRun h hdr low hj l x ok hi
  have fit : Base i j + 256*n < 2^64 := by
    have := width_max d j
    have := l.bound
    unfold Base
    omega
  have first := l.keep beg.saved
  have room : Room (a.getReg .x30) := by
    rw [first.path]
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  obtain ⟨u,out⟩ := walk h (hdr.move beg.saved.mem) low (lt_of_lt_of_le hi (width_max d j)) l.bound hj first.path beg.value beg.atPC first.port room fit beg.base beg.serial
  have held := beg.saved.trans out.hold
  obtain ⟨_,p,site,frame,keep⟩ := saving h out.done (l.keep held) hi
  have last : SharedRun h u (save.res.toState u) 0 6 :=
    fun q _ => (saving q out.done (l.keep held) hi).1
  refine ⟨_,((beg.run.trans out.run).trans last).weaken (by omega),p,site,held.mem.trans frame,
    (beg.keep.trans out.keep).trans keep,held.reg .x29 (by decide),held.reg .x31 (by decide),
    out.rad,?_,?_⟩
  · intro k hk eq
    exact keep _ (by omega) (out.sibling k hk (eq.trans (beg.saved.reg .x29 (by decide)).symm))
  · intro k hk eq
    exact keep _ (by decide) (out.guard k hk (eq.trans (beg.saved.reg .x31 (by decide)).symm))

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
