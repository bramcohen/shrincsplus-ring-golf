import SignLogA5IndexedReturn2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
open Stores.Owner.Lazy (source)

open Stores.Owner.Heap (menu_update baseAt)
open Stores.Owner.Lazy (frame_span frame_ne)
open Attached.Route (OwnerInputs)
open TopSeek (loc)

theorem tipTest (active : Active h s c) (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (room : endAt s j < limitAt s j) :
    ∃ u, Steps image s 6 6 u ∧ u.pc = h.tip ∧ u.getReg .x4 = framePtr j ∧ TopSeek.Kept s u := by
  have size : 3 < h.count := by cases h <;> decide
  have := width h
  have bound : j < 128 := by omega
  have node : Stores.Owner.OpenNode s (framePtr j) 0 :=
    ⟨by rw [BitVec.ult,decide_eq_true_eq]; exact room,
      ((active.cells j (by omega) hi).leaf leaf).1⟩
  obtain ⟨u,run,next,pos,kept⟩ :=
    First.nodeTest (h := h) node pc ptr (frame_span bound) active.root (frame_ne (by omega) bound)
  exact ⟨u,run,next.trans (by cases h <;> rfl),pos,kept⟩

theorem menuParams (start : SearchStart h s t) (keep : OwnerInputs t u) : Stores.Menu.Parameters u :=
  start.ready.parameters.keep (fun z hz => keep z (.inr (.inr (.inr hz)))) (keep _ (by decide))

theorem tipControl {q : Hash} (e : Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j))
    (ctrl : Control x s) : Control x u := by
  have := e.frame_lo
  have := e.apart
  have := e.list_hi
  have := e.owner
  refine ⟨(out.saved _ (by decide)).trans ctrl.ctrl,Eq.trans ?_ ctrl.link⟩
  have addr : (0x100000 : Word).toNat = 0x100000 := rfl
  refine out.frame _ ?_ (by omega) (by omega) ?_
  · unfold Alias29.U2752.Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
    omega
  · intro i found
    obtain ⟨lo,hi,_⟩ := Alias29.U2752.Signer.OwnerTip.search_found found
    omega

structure TipOut (x : Paid) (h : Height) (c : ℕ → ℕ) (s u : MachineState) (j : ℕ) : Prop where
  active : Active h u (bump c j 1)
  control : Control x u
  pc : u.pc = loc h.seek 18
  ptr : u.getReg .x4 = framePtr j
  update : Update s u j 1
  copy : KeptCopy s u

theorem AtTip.finish {oracle : Hash} (l : AtTip h c s j) (lay : Layout h A c s)
    (leaf : h.count ≤ j) (hi : j < 2*h.count) (ctrl : Control x s)
    (out : Alias29.U2752.Signer.OwnerMenu.Result oracle s t u h.tip (Stores.Owner.Heap.baseAt j) (A j) (c j)) : TipOut x h c s u j := by
  have := width h
  have e := (l.entry lay leaf hi).1
  have up := menu_update (j := j) (by omega) e out
  have v := l.active
  refine ⟨⟨v.toInventory.append up (by omega) hi l.room,out.ports.state,
    (out.saved _ (by decide)).trans v.root,(out.saved _ (by decide)).trans v.pass,
    ⟨out.ports.mode,out.ports.src,out.ports.len,out.ports.dst,out.divisor.trans v.ports.radix⟩⟩,
    tipControl (h := h) (A := A) (c := c) (j := j) e out ctrl,?_,
    (out.saved _ (by decide)).trans l.ptr,up,(tipPreserves e out).2⟩
  rw [out.pc,Alias29.U2752.Signer.OwnerTip.dispatch,v.pass,if_pos rfl]
  cases h <;> rfl

#print axioms tipTest
#print axioms menuParams
#print axioms tipControl
#print axioms AtTip.finish
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
