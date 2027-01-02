import SignLogCapReadyArrival2752
import SignLogCapInsertionArrival2752
import SignLogCapChildCut2752
import SignLogCapChildPending2752
import SignLogCapChildCutBank2752

namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

section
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
open TopSeek (loc)
variable {P : Word → Prop} {s u : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j i m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}

theorem TwoBanks.readyArrival (banks : TwoBanks P l p (raised u) b xs ys) (pool : Pool P)
    (path : Prefix image h ownerStop s u i) (budget : i+9761+reserve ≤ m)
    (refusals : pad u = pad s) (credit : slots u = slots s)
    (pc : u.pc = loc (Site.owner l).seek 18) (node : u.getReg .x4 = (Site.owner l).childFrame b)
    (pick : Pick (.owner l) (raised u) b j) (bound : j < 12250)
    (ctrl : Control l p c (raised u)) (ctx : Context p a sa (raised u))
    (current : EntryTree (raised u) (top (Signer.Scan.PathWire.owner (profile p)))
      ((Site.owner l).itemPtr (raised u) b j))
    (data : Record (raised u) ((Site.owner l).itemPtr (raised u) b j) y)
    (tag : Append.pointer (raised u) ((Site.owner l).itemPtr (raised u) b j+24) =
      BitVec.ofNat 64 (rowTag 0 y).val)
    (ready : ChildReady (raised u))
    (next : ∀ t, Boundary (.owner l) (raised u) t → Fixed (raised u) t → ChildReady t →
      ChildInsert.MenuSame (raised u) t →
      TwoBanks P l p t b xs ys → X (ordinal b j+1) t reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) s m := by
  have opp : Resident l p (raised u) (!b) ys := by
    obtain ⟨_,_,_,_,_,_,_,other,_⟩ := banks
    exact other.resident
  obtain ⟨ps,d,fresh,tree,others⟩ := opp.scan pick bound pc node current data tag
  exact ⟨u,i,reserve,ps,d,path,budget,refusals,credit,fresh,ctrl,ctx,pick.step,tree,others,ready,
    fun t out fixed result menu => next t out fixed result menu (banks.move pool out fixed)⟩
end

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
variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.readyArrival (call : Insertion P l p c b j y s) (pool : Pool P)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted P l p s b (xs.take j) base ps ends)
    (other : Planted P l p s (!b) ys alt qs peer)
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
      TwoBanks P l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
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
  refine banks.readyArrival pool (path.trans run) (reserve := reserve) (by omega)
    (mem.counters.1.trans refusals) (mem.counters.2.trans credit) rfl
    ((ins.regs .x4 (by decide)).trans call.node) pick bound ctrl (ctx.move mem.inputs)
    ?_ ?_ ?_ (ready.insert ins pool cell call.node) (next v ins)
  · rw [addr]; exact tree
  · rw [addr]; exact data
  · rw [addr]; exact tag
end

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
open LogCap.OwnerPass (Context)
variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.cutArrival (call : Insertion P l p c b j y s) (pool : Pool P)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted P l p s b (xs.take j) base ps ends)
    (other : Planted P l p s (!b) ys alt qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (free : ∀ i, peer i ≠ s.getReg .x8+28)
    (zero : Append.pointer s (s.getReg .x8+28) = 0)
    (path : Prefix image h ownerStop start t n) (cut : Prefix image h ownerStop t s 42)
    (budget : n+12374+reserve ≤ m) (keep : ControlMemory start s)
    (ctx : Context p a sa start) (ready : ChildReady s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      TwoBanks P l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have valid := pool.entry _ call.area.root
  have pend := ChildInsert.pending valid (space (rowTag 0 y)) zero
  exact call.readyArrival pool fresh bound bank other apart space free pend
    (path.trans cut) (by omega) keep.counters.1 keep.counters.2
    (ctx.move keep.inputs) ready next
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open ChildInsert (PairMemory)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (Context)
variable {P : Word → Prop} {start s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {j n m reserve : Nat} {y : RowLabel}
    {h : Hash} {c : Fin (newCT 0)} {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {base alt : Word} {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Insertion.bankArrival {H i r : Nat} {L : ChildInsert.Layout H} {A : Word → Prop}
    (call : Insertion L.occupiedSpace l p c b j y s) (same : PairMemory t s)
    (addr : s.getReg .x8 = TopHash.slot t)
    (hi : 2 ≤ i) (ci : L.cap i = 12250) (hr : 2 ≤ r) (cr : L.cap r = 12250)
    (sub : ∀ z, A z → L.occupiedSpace z) (unused : ¬ A (TopHash.slot t))
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted L.occupiedSpace l p t b (xs.take j) (L.limit i) ps ends)
    (other : Planted L.occupiedSpace l p t (!b) ys (L.limit r) qs peer)
    (apart : ∀ i r, ends i ≠ peer r)
    (ours : ∀ k, ∀ w ∈ ps k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (theirs : ∀ k, ∀ w ∈ qs k, Allocated A t (top (Signer.Scan.PathWire.owner (profile p))) w)
    (zero : Append.pointer s (s.getReg .x8+28) = 0)
    (path : Prefix image h ownerStop start t n) (cut : Prefix image h ownerStop t s 42)
    (budget : n+12374+reserve ≤ m) (keep : ControlMemory start t)
    (ctx : Context p a sa start) (ready : ChildReady s)
    (next : ∀ t, Inserted (.owner l) s t (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned t)) w →
      Fixed (raised ((Site.owner l).returned t)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned t)) w →
      TwoBanks L.occupiedSpace l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have slot : L.occupiedSpace (TopHash.slot t) := addr ▸ call.area.root
  obtain ⟨left,space⟩ := same.bank bank hi ci slot sub unused ours
  obtain ⟨right,free⟩ := same.bank other hr cr slot sub unused theirs
  have ctrl : ControlMemory start s := fun z hz => (same.controls z hz).trans (keep z hz)
  rw [← addr] at space free
  exact call.cutArrival L.pool fresh bound left right apart space free zero path cut
    budget ctrl ctx ready next
end

end Alias29.U2752.LogHeads.Bucket.Site
