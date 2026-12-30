import SignLogCapChildFrames2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Signer.OwnerTip (read w)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipSite)
open TopSeek (word)
variable {h : Height} {s t entry : MachineState} {j : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {l : OwnerOffer.Tree}

def frameNumber (j : Nat) := 0x101000+64*j

theorem readFrame (s : MachineState) (j off : Nat) (hi : j < 128) :
    read s (frameNumber j+off) = (word s (framePtr j) off).toNat := by
  rw [TopSeek.word_eq_getWord32 (Lazy.frame_span hi).1,BitVec.zeroExtend,
    BitVec.toNat_setWidth_of_le (by decide),Signer.OwnerTip.read,Signer.OwnerTip.w,BitVec.ofNat_add]
  rfl

theorem tipParams (lo : h.count ≤ j) (hi : j < 2*h.count) :
    remaining h j = 0 ∧ parentMod h j = 256 := by
  constructor
  · have idx : j.log2 = h.value.toNat := by
      rw [Nat.log2_eq_iff (by have := Heap.width h; omega)]
      exact ⟨lo,by rw [pow_succ,Nat.mul_comm]; exact hi⟩
    rw [remaining,idx,Nat.sub_self]
  · cases h <;> simp only [Height.count,Height.value,show (4 : Word).toNat = 4 by rfl,
      show (5 : Word).toNat = 5 by rfl,show (6 : Word).toNat = 6 by rfl] at lo hi
    all_goals simp only [parentMod,moduli,Heap.rowModulus]; split_ifs <;> omega

theorem Frames.tipEntry (a : Frames h s c v) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = TopSeek.loc l.seek 65) (ptr : s.getReg .x4 = framePtr j)
    (room : c j < (childLayout h).cap j) (ready : ChildReady s)
    (fr : Frozen entry s) (tab : Menu.Table entry)
    (degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7) :
    Signer.OwnerMenu.Entry s (TopSeek.loc l.seek 65) (frameNumber j) ((childLayout h).base j) (c j) := by
  have count : 2 ≤ h.count := by cases h <;> decide
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have lo : 2 ≤ j := by omega
  have b := a.placed.cells j (by omega) hi
  have low := b.low
  have align := b.align
  rw [a.placed.bases j lo hi] at low align
  have window := a.placed.window lo hi
  have bound := ((childLayout h).range lo room).2.1
  unfold Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot at bound
  obtain ⟨cap,_,eq,limit⟩ := b.capacity
  rw [a.placed.bases j lo hi,a.placed.limits j lo hi,
    Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout.slot] at eq
  have mx := limit leaf
  refine ⟨⟨ptr,by unfold frameNumber; omega,?_,?_,align,by unfold frameNumber; omega,by omega⟩,
    tipSite l,pc,by unfold frameNumber; omega,low,bound,?_,by omega,
    ⟨ready.stack,ready.hash,ready.src,ready.len,ready.dst⟩,?_,?_⟩
  · have r := readFrame s j 0 small
    rw [Nat.add_zero,← TopSeek.first_eq] at r
    exact r.trans (a.placed.bases j lo hi)
  · exact (readFrame s j 4 small).trans window.endEq
  · rw [readFrame s j 40 small,(b.leaf leaf).2]
    omega
  · apply tab.keep
    intro z hz
    have := hz.bounds
    exact fr z (by omega)
  · intro k hk
    rw [fr.degree_eq]
    exact degree k hk

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
