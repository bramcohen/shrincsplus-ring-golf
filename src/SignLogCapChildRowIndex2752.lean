import SignLogCapChildAtRow2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension".
The row facts are those of SignOwnerLazyEntry, with the owner prefix
on the installed image. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (reloadParent enter selectChild)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RowStart Available Bypassed)
variable {h : Height} {l : OwnerOffer.Tree} {s t : MachineState} {j n k i r : Nat}

private theorem AtRow.logDisp (a : AtRow h s t j n k) (b : Row s j n k) :
    displacement t = atByte (32*(n/2)) := by
  have := b.small
  apply BitVec.eq_of_toNat_eq
  rw [displacement,a.step,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,atByte,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),atByte,BitVec.toNat_ofNat]
  omega

theorem AtRow.logStop (a : AtRow h s t j n k) (b : Row s j n k) :
    limit t = partner s j n (count n) := by
  have bit : (atByte (n%2) <<< (5:Nat)) = atByte (32*(n%2)) := by
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  have addr : startAt t .x8 = TopSeek.first s (framePtr (peer j n)) := by
    rw [startAt,a.other,TopSeek.first,MachineState.getMem,a.mem]; rfl
  rw [limit,addr,a.logDisp b,a.side,bit,partner,show count n = n/2+n%2 by unfold count; omega,
    record_add]
  rfl

theorem AtRow.logDraw (a : AtRow h s t j n k) (b : Row s j n k) :
    current t = drawn s j n := by
  rw [current,a.logDisp b,startAt,a.draw,TopSeek.first,MachineState.getMem,a.mem]
  rfl

theorem AtRow.logSlot (a : AtRow h s t j n k) (i : Nat) :
    TopSeek.slot t i = partner s j n (k+i) := by
  rw [TopSeek.slot,a.cursor,partner,partner,record_add]
  rfl

theorem AtRow.logAvailable (a : AtRow h s t j n k) (b : Row s j n k) (lt : k+i < count n) :
    Available t i := by
  have valid := b.others.span lt
  rw [Available,a.logSlot,a.logStop b]
  refine ⟨?_,valid.align,valid.hi⟩
  rw [BitVec.ult,decide_eq_true_eq,partner,partner,b.others.addr lt.le,b.others.addr le_rfl]
  omega

theorem AtRow.logTest (a : AtRow h s t j n k) (b : Row s j n k) (i : Nat) :
    label t (current t) = label t (TopSeek.slot t i) ↔ equal s j n (k+i) := by
  rw [a.logDraw b,a.logSlot,label,label,word,word,MachineState.getMem,MachineState.getMem,a.mem]
  rfl

theorem AtRow.logSkip (a : AtRow h s t j n k) (b : Row s j n k) (le : k+r ≤ count n)
    (none : missed s j n k r) : Bypassed t r :=
  fun i hi => ⟨a.logAvailable b (by omega),fun eq => none i hi ((a.logTest b i).mp eq)⟩

theorem AtRow.logStart (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (deep : 1 < j) : RowStart l t := by
  have pc := a.pc
  rw [siteHeight_seek] at pc
  have hi := b.high
  refine ⟨pc,(a.regs _ (by decide)).trans b.pass,?_,?_,?_,?_,?_⟩
  · rw [a.ptr,a.regs .x6 (by decide),b.root]
    exact frame_ne deep (by omega)
  · rw [a.other]; exact b.children.2
  · rw [a.draw]; exact b.children.1
  · rw [a.logDraw b]; exact ⟨b.drawn.align,b.drawn.hi⟩
  · rw [a.ptr]; exact b.span

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
