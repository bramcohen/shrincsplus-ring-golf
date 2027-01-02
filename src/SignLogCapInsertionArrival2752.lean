import SignLogCapChildControl2752

namespace Alias29.U2752.LogHeads.Bucket.Site
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (word field first first_eq word_eq_getWord32)
variable {s t : MachineState} {l : Tree} {b : Bool} {d : Word}
    {P : Word → Prop} {j : Nat}

theorem Inserted.item (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (j : Nat) :
    (Site.owner l).itemPtr (raised ((Site.owner l).returned t)) b j =
    (Site.owner l).itemPtr s b j := by
  let q := (Site.owner l).childFrame b
  have lo := (pool.link cell).1
  have ht : t.getReg .x4 = q := (ins.regs .x4 (by decide)).trans node
  have ne : q ≠ alignToDword d := by
    have small : q.toNat < 0x104000 := by unfold q; cases l <;> cases b <;> decide
    intro eq
    rw [eq] at small
    omega
  have initial : first t q = first s q := by
    have same : t.getMem q = s.getMem q :=
      (congrFun ins.mem q).trans (MachineState.getMem_setMem_ne ne)
    unfold first
    rw [same]
  have second : first (raised ((Site.owner l).returned t)) q = first t q := by
    have aligned := (child_span (Site.owner l) b).1
    rw [first_eq,first_eq,word_eq_getWord32 aligned,word_eq_getWord32 aligned]
    change (((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getWord32 (q + 0)).zeroExtend 64 =
      (t.getWord32 (q + 0)).zeroExtend 64
    rw [show q + 0 = q from BitVec.add_zero _,ht,WordMem.getWord32_setWord32_ne _ _ _ _
      (by unfold q; cases l <;> cases b <;> decide)
      (by unfold q; cases l <;> cases b <;> decide)
      (by unfold q; cases l <;> cases b <;> decide)]
    rfl
  exact congrArg (· + BitVec.ofNat 64 (32*j)) (second.trans initial)

theorem Inserted.pick (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (near : Append.parent s = s.getReg .x6) (root : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (left : word s 0x101040 16 = 0x101080)
    (index : (word s 0x101040 24).toNat = ordinal b j)
    (clear : word s 0x101040 28 = 0) :
    Pick (.owner l) (raised ((Site.owner l).returned t)) b j := by
  let v := (Site.owner l).returned t
  have lo := (pool.link cell).1
  have keep (q : Word) (low : q.toNat < 0x104000)
      (away : q ≠ (Site.owner l).childFrame b) : v.getMem q = s.getMem q :=
    ins.keepChild node q (fun e => by rw [e] at low; omega) away
  have cur : v.getReg .x4 = (Site.owner l).childFrame b :=
    (ins.regs .x4 (by decide)).trans node
  have par : TopSeek.field v 20 = 0x101040 := by
    rw [TopSeek.field,cur,word_eq_getWord32 (child_span (Site.owner l) b).1]
    unfold Append.parent Append.pointer at near
    rw [node] at near
    rw [WordMem.getWord32_eq] at near ⊢
    rw [keep _ (by cases l <;> cases b <;> decide) (by cases l <;> cases b <;> decide)]
    exact near.trans root
  have r : (raised v).getReg .x4 = 0x101040 := par
  have same (off : Nat) (ok : off = 16 ∨ off = 24 ∨ off = 28) :
      TopSeek.field (raised v) off = word s 0x101040 off := by
    rw [TopSeek.field,r]
    unfold word
    rw [ins.keepChild node _
      (by intro eq; rw [← eq] at lo; rcases ok with rfl|rfl|rfl <;> exact absurd lo (by decide))
      (by rcases ok with rfl|rfl|rfl <;> cases l <;> cases b <;> decide)]
  refine ⟨r,r.trans ((ins.regs .x6 (by decide)).trans root).symm,
    (ins.regs .x7 (by decide)).trans mode,?_,?_,?_⟩
  · exact (same 16 (by decide)).trans left
  · exact (congrArg BitVec.toNat (same 24 (by decide))).trans index
  · exact (same 28 (by decide)).trans clear
end

section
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
end

end Alias29.U2752.LogHeads.Bucket.Site
