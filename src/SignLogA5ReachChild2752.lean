import SignLogA5ReachHandoff2752

/-! Pay the indexed turn using room at the matched child. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Reserve (rank heapBlocks suffix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {x : Paid} {h : Height} {s a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {j n k r : ℕ}

open Attached.Route (height)
open Reserve (total blockLeft slotBlocks)
open RowWindow (Charge)
open Alias29.U2752.LogCap.OwnerPass (slots pad)
variable {u : MachineState} {b o B O m t : ℕ}

theorem Turn.join (tail : Turn x h a u b o) (run : Charge x.h s u t m)
    (same : slots u = slots s) (small : pad u = pad s) (hb : t+b ≤ B) (ho : m+o ≤ O) :
    Turn x h a s B O := by
  obtain ⟨v,c,d,bill,stop|next⟩ := tail
  · exact ⟨v,t+c,m+d,run.trans bill,.inl ⟨stop.1,by omega,by omega⟩⟩
  obtain ⟨fr,num,low,i,j,le,cap,out⟩ := next
  refine ⟨v,t+c,m+d,run.trans bill,.inr ⟨fr,num.trans same,low.trans small,i,j,
    by omega,by omega,?_⟩⟩
  rcases out with ⟨atV,lt⟩|offer
  · exact .inl ⟨atV,by omega⟩
  · exact .inr offer

theorem part (f : ℕ → ℕ) (lo : 1 ≤ j) (hi : j ≤ n) : f j ≤ total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases last : j = n+1
    · rw [last]; omega
    · have := ih (by omega); omega

theorem indexed (eq : h = height x.p) (bucket : Bucket x h a) : Indexed x h a := by
  intro A c L s j n k r held fr cut child
  have old := cut.both
  have hi : j < 2*h.count := by have := cut.hi; omega
  obtain ⟨u,bill,stop|⟨stable,pair⟩⟩ := indexedRun eq fr cut child
  · have available := Reserve.available old.left.toInventory cut.deep.le hi cut.room
    have le := part (blockLeft h.count s c) cut.deep.le (by omega : j ≤ 2*h.count-1)
    rw [blockLeft,slotBlocks,if_pos cut.hi] at le
    have floor := Reserve.floor A c L s j
    refine ⟨u,1,2630,bill,.inl ⟨stop,?_,?_⟩⟩
    · unfold heapBlocks; omega
    · unfold ordinary; omega
  obtain ⟨_,_,left,_⟩ := cut.rows
  obtain ⟨m,src,prev,wait⟩ := cut.spine.pop cut.deep
  have rest := cut.rest.returnTo src pair.left.update pair.right.update (fun _ => pair.rest child cut.draw)
  have sup := wait.supplied src pair.left.update pair.right.update
  rw [show j/2 = 1 by omega] at src rest sup
  have saved := left.hit.saved (Deep.rowLink h left.row)
  have cost := Reserve.chargeIndexed old.ok.book.left pair.sound.book.left child cut.draw
    saved.1 saved.2 pair.left cut.room L
  have debit := Reserve.heapDebit old.left.toInventory cut.deep.le hi cut.room pair.left.update
  rw [slotBlocks,if_pos cut.hi] at debit
  have more : Stores.OwnerOffer.count u ≠ 0 := by rw [stable.quiet.number]; exact old.more
  have input := pair.left.root src sup.draw sup.step sup.zero (pair.left.control old.ctrl)
  obtain ⟨fu,num,pads⟩ := stableFrame fr stable pair.left.active.base
  have tail := handoff bucket eq (held.quiet stable.quiet stable.quiet) fu sup.draw input
    pair.sound pair.context pair.heads pair.directory rest more
  unfold minimal at tail ⊢
  apply Turn.join tail bill num pads
  · omega
  · unfold ordinary; omega

#print axioms Turn.join
#print axioms part
#print axioms indexed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
