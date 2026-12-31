import SignLogCapChildStart2752

/-! See docs/reduction/SignLogCapInsertionArrival2752.md. -/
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

structure Insertion (P : Word → Prop) (l : Tree) (p : Place) (c : Fin (newCT 0))
    (b : Bool) (j : Nat) (y : RowLabel) (s : MachineState) : Prop where
  pc : s.pc = (Site.owner l).insertPC
  node : s.getReg .x4 = (Site.owner l).childFrame b
  near : Append.parent s = s.getReg .x6
  root : s.getReg .x6 = 0x101040
  mode : s.getReg .x7 = 0
  left : word s 0x101040 16 = 0x101080
  index : (word s 0x101040 24).toNat = ordinal b j
  clear : word s 0x101040 28 = 0
  ctrl : AtChild l p c s
  address : s.getReg .x8 = (Site.owner l).itemPtr s b j
  key : s.getReg .x16 = BitVec.ofNat 64 (rowTag 0 y).val
  reg : Encodes y (s.getReg .x13) (s.getReg .x15)
  data : Record s (s.getReg .x8) y
  tag : Append.pointer s (s.getReg .x8+24) = BitVec.ofNat 64 (rowTag 0 y).val
  tree : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8)
  area : Allocated P s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8)

variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.arrival (call : Insertion P l p c b j y s) (pool : Pool P)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted P l p s b (xs.take j) base ps ends)
    (other : Planted P l p s (!b) ys alt qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (free : ∀ i, peer i ≠ s.getReg .x8+28)
    (pending : Append.Pending s (ends (rowTag 0 y)) (s.getReg .x8))
    (path : Prefix image h ownerStop start s n) (budget : n+12332+reserve ≤ m)
    (refusals : pad s = pad start) (credit : slots s = slots start)
    (ctx : Context p a sa s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w →
      TwoBanks P l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    Arrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  obtain ⟨v,i,run,cost,ins,ours,theirs,tree,data,tag⟩ :=
    bank.append other pool h fresh rfl call.pc call.node call.near call.mode call.key call.reg
      pending call.data call.tag call.tree call.area space (apart _)
  have banks := TwoBanks.update ours theirs apart free
  have cell := bank.cells (rowTag 0 y)
  have mem := ins.controls pool cell call.node
  have pick := ins.pick pool cell call.node call.near call.root call.mode call.left call.index call.clear
  have ctrl := call.ctrl.control mem pick.root (ins.regs .x3 (by decide))
    (ins.regs .x2 (by decide)) (ins.regs .x26 (by decide))
  have addr := (ins.item pool cell call.node j).trans call.address.symm
  refine banks.arrival pool (path.trans run) (reserve := reserve) (by omega)
    (mem.counters.1.trans refusals) (mem.counters.2.trans credit) rfl
    ((ins.regs .x4 (by decide)).trans call.node) pick bound ctrl (ctx.move mem.inputs)
    ?_ ?_ ?_ (next v ins)
  · rw [addr]; exact tree
  · rw [addr]; exact data
  · rw [addr]; exact tag

end Alias29.U2752.LogHeads.Bucket.Site
