import SignLogCapMenuFrozen2752
import SignLogCapChildReady2752

/-! See docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Outside query)
open Signer.Scan.Stores.OwnerOffer.Callback (Away refusals)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1500000

def MenuSame (s t : MachineState) : Prop :=
  ∀ z : Word, z ≠ 0x18f8 →
    (z.toNat < 0x1928 ∨ (0x44000 ≤ z.toNat ∧ z.toNat < 0x48000) ∨
     0x800000 ≤ z.toNat) → t.getMem z = s.getMem z

def rebase (entry t : MachineState) :=
  entry.setMem 0x18f8 (t.getMem 0x18f8)

variable {s t u entry start : MachineState} {l : Tree} {h : Hash} {d : Word}
  {b : Bool} {ps qs : List Word} {xs ys : List RowLabel} {x y : RowLabel}

theorem MenuSame.trans (a : MenuSame s t) (b : MenuSame t u) : MenuSame s u :=
  fun z ne hz => (b z ne hz).trans (a z ne hz)

theorem MenuSame.symm (a : MenuSame s t) : MenuSame t s :=
  fun z ne hz => (a z ne hz).symm

theorem MenuSame.patch (entry t : MachineState) : MenuSame entry (rebase entry t) :=
  fun _ ne _ => MachineState.getMem_setMem_ne ne

theorem MenuSame.ofFrozen (a : Frozen s t) : MenuSame s t := fun z _ hz => a z hz

theorem frozen_iff (a : Frozen entry s) : MenuSame s t ↔ Frozen (rebase entry t) t := by
  constructor
  · intro keep z hz
    by_cases eq : z = 0x18f8
    · rw [eq,rebase,MachineState.getMem_setMem_eq]
    exact (keep z eq hz).trans ((a z hz).trans ((MenuSame.patch entry t) z eq hz).symm)
  · intro f
    exact ((MenuSame.ofFrozen a).symm.trans (MenuSame.patch entry t)).trans (MenuSame.ofFrozen f)

theorem frozen_counter (a : Frozen entry s) (keep : MenuSame s t) :
    Frozen entry t ↔ t.getMem 0x18f8 = entry.getMem 0x18f8 := by
  constructor
  · exact fun f => f _ (.inl (by decide))
  · intro pad z hz
    by_cases eq : z = 0x18f8
    · rw [eq]; exact pad
    exact (keep z eq hz).trans (a z hz)

theorem callbackMenu (res : resumed h l s t) :
    MenuSame s t ∧ t.getMem 0x18f8 = refusals s (h (query s)) := by
  refine ⟨?_,res.1.pad⟩
  intro z ne hz
  apply res.1.frame
  · exact ⟨by unfold Outside; omega,by omega,by omega,ne⟩
  · rintro rfl; exact absurd hz (by decide)

theorem reloadMenu (get : Reload s t) : MenuSame s t :=
  fun z _ _ => congrFun get.mem z

theorem routeMenu (node : s.getReg .x4 = 0x101040)
    (go : Routed (.owner l) s u b y x ps d xs) : MenuSame s u := by
  intro z _ hz
  obtain ⟨_,_,_,mem,_⟩ := go.rest
  refine (congrFun mem z).trans (MachineState.getMem_setMem_ne ?_)
  intro eq
  rw [eq,Scan.cur,node] at hz
  exact absurd hz (by decide)

theorem reachMenu (seen : Reach (.owner l) (resumed h l) b y d start ps xs s qs ys) :
    MenuSame start s := by
  induction seen with
  | initial => exact fun _ _ _ => rfl
  | next prev scan go res get pc ih =>
    exact ((ih.trans (routeMenu scan.zone.root go)).trans (callbackMenu res).1).trans (reloadMenu get)

theorem advanceMenu (node : s.getReg .x4 = 0x101040) (adv : Advanced (.owner l) s t) :
    MenuSame s t := by
  intro z _ hz
  apply adv.keep
  intro eq
  rw [eq,TopSeek.stateAddr,node] at hz
  exact absurd hz (by decide)

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
