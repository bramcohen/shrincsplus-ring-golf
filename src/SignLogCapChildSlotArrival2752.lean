import SignLogCapChildBankSlots2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (Context pad slots)
open TopSeek (word)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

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

end Alias29.U2752.LogHeads.Bucket.Site
