import SignLogCapChildBankSlots2752
import SignLogCapChildSweepFilled2752

namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (Context pad slots)
open ChildInsert (Layout BankSlots SlotBanks)
variable {H i r m' : Nat} {L : ChildInsert.Layout H} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.slotArrival (call : Insertion L.occupiedSpace l p c b j y s)
    (first : BankSlots L i j ps) (second : BankSlots L r m' qs)
    (pos : (s.getReg .x8).toNat = L.slot i j)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted L.occupiedSpace l p s b (xs.take j) (L.limit i) ps ends)
    (other : Planted L.occupiedSpace l p s (!b) ys (L.limit r) qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (free : ∀ i, peer i ≠ s.getReg .x8+28)
    (pending : Append.Pending s (ends (rowTag 0 y)) (s.getReg .x8))
    (path : Prefix image h ownerStop start s n) (budget : n+12332+reserve ≤ m)
    (refusals : pad s = pad start) (credit : slots s = slots start)
    (ctx : Context p a sa s) (ready : ChildReady s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      SlotBanks L l p w b i r (j+1) m' (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have pool := L.pool
  obtain ⟨v,len,run,cost,ins,ours,theirs,tree,data,tag⟩ :=
    bank.append other pool h fresh rfl call.pc call.node call.near call.mode call.key call.reg
      pending call.data call.tag call.tree call.area space (apart _)
  have banks := SlotBanks.update ours theirs first second pos apart free
  have cell := bank.cells (rowTag 0 y)
  have mem := ins.controls pool cell call.node
  have pick := ins.pick pool cell call.node call.near call.root call.mode call.left call.index call.clear
  have ctrl := call.ctrl.control mem pick.root (ins.regs .x3 (by decide))
    (ins.regs .x2 (by decide)) (ins.regs .x26 (by decide))
  have addr := (ins.item pool cell call.node j).trans call.address.symm
  refine banks.banks.readyArrival pool (path.trans run) (reserve := reserve) (by omega)
    (mem.counters.1.trans refusals) (mem.counters.2.trans credit) rfl
    ((ins.regs .x4 (by decide)).trans call.node) pick bound ctrl (ctx.move mem.inputs)
    ?_ ?_ ?_ (ready.insert ins pool cell call.node) (fun w out fixed readyW menu _ =>
      next v ins w out fixed readyW menu (banks.move out fixed))
  · rw [addr]; exact tree
  · rw [addr]; exact data
  · rw [addr]; exact tag
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open ChildInsert (PairMemory SlotBank SlotBanks pending)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (Context slots)
variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.filledArrival {H i r m' : Nat} {L : ChildInsert.Layout H} {A : Word → Prop}
    (call : Insertion L.occupiedSpace l p c b j y s) (same : PairMemory t s)
    {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}
    (filled : L.Filled count depth modulus value s)
    (pos : (TopHash.slot t).toNat = L.slot i j)
    (addr : s.getReg .x8 = TopHash.slot t)
    (hi : 2 ≤ i) (ci : L.cap i = 12250) (hr : 2 ≤ r) (cr : L.cap r = 12250)
    (sub : ∀ z, A z → L.occupiedSpace z) (unused : ¬ A (TopHash.slot t))
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : SlotBank L l p t b i j (xs.take j) ps ends)
    (other : SlotBank L l p t (!b) r m' ys qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (ours : ∀ k, ∀ w ∈ ps k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (theirs : ∀ k, ∀ w ∈ qs k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (zero : Append.pointer s (s.getReg .x8+28) = 0)
    (path : Prefix image h ownerStop start t n) (cut : Prefix image h ownerStop t s 42)
    (budget : n+12374+reserve ≤ m) (keep : ControlMemory start t)
    (ctx : Context p a sa start) (ready : ChildReady s)
    (next : ∀ d, LinkCell L.occupiedSpace d → ∀ t, Inserted (.owner l) s t d →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      L.Filled count depth modulus value w →
      SlotBanks L l p w b i r (j+1) m' (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have slot : L.occupiedSpace (TopHash.slot t) := addr ▸ call.area.root
  obtain ⟨left,space⟩ := same.bank bank.planted hi ci slot sub unused ours
  obtain ⟨right,free⟩ := same.bank other.planted hr cr slot sub unused theirs
  have ctrl : ControlMemory start s := fun z hz => (same.controls z hz).trans (keep z hz)
  rw [← addr] at space free
  have pend := pending (L.pool.entry _ call.area.root) (space (rowTag 0 y)) zero
  have cell := left.cells (rowTag 0 y)
  refine call.slotArrival (reserve := reserve) bank.slots other.slots (by rw [addr,pos]) fresh bound left right
    apart space free pend (path.trans cut) (by omega) ctrl.counters.1 ctrl.counters.2
    (ctx.move ctrl.inputs) ready ?_
  intro v ins w out fixed rw' menu banks
  exact next _ cell v ins w out fixed rw' menu (filled.sweep ins cell call.node fixed) banks
end

end Alias29.U2752.LogHeads.Bucket.Site
