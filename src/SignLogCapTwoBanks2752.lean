import SignLogCapForest2752

namespace Alias29.U2752.LogHeads.Bucket.Site
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt d x : Word} {ps qs : Fin 128 → List Word}
    {ends other : Fin 128 → Word} {j : Nat} {k : Fin 128} {y : RowLabel}

theorem Allocated.root (a : Allocated P s j x) : P x := by
  cases j with
  | zero => exact a
  | succ _ => exact a.1

theorem Inserted.headPtr (ins : Inserted (.owner l) s t d)
    (lo : 0x104000 ≤ (alignToDword d).toNat)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) (r : Bool) :
    Append.pointer (raised ((Site.owner l).returned t)) ((Site.owner l).childFrame r + 8) =
    Append.pointer s ((Site.owner l).childFrame r + 8) := by
  let q := alignToDword ((Site.owner l).childFrame r + 8)
  have high : q ≠ alignToDword d := by
    have low : q.toNat < 0x104000 := by unfold q; cases l <;> cases r <;> decide
    intro eq
    rw [eq] at low
    omega
  have low : q ≠ alignToDword (t.getReg .x4+4) := by
    rw [ins.regs .x4 (by decide),node]
    unfold q; cases l <;> cases b <;> cases r <;> decide
  have keep : (raised ((Site.owner l).returned t)).getMem q = s.getMem q := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem q = _
    refine Eq.trans (b := t.getMem q) ?_ ((congrFun ins.mem q).trans (MachineState.getMem_setMem_ne high))
    exact MachineState.getMem_setMem_ne low
  unfold Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep]

theorem Planted.replant (a : Planted P l p s b xs base ps ends)
    (opp : Planted P l p s (!b) ys alt qs other) (pool : Pool P)
    (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (ins : Inserted (.owner l) s t (ends k))
    (tree : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) x)
    (area : Allocated P s (top (Signer.Scan.PathWire.owner (profile p))) x)
    (left : Bank (.owner l) ((Site.owner l).returned t) base (rowTag 0)
      (added ps k x) (moved ends k x) (xs ++ [y]))
    (right : Bank (.owner l) ((Site.owner l).returned t) alt (rowTag 0) qs other ys) :
    Planted P l p (raised ((Site.owner l).returned t)) b (xs ++ [y]) base
      (added ps k x) (moved ends k x) ∧
    Planted P l p (raised ((Site.owner l).returned t)) (!b) ys alt qs other := by
  have frame := ins.treeFrame pool (a.cells k) node
  have keep := ins.headPtr (pool.link (a.cells k)).1 node
  refine ⟨⟨(keep b).trans a.ptr,left.raised,a.trees.add frame k tree area,?_⟩,
    ⟨(keep (!b)).trans opp.ptr,right.raised,opp.trees.move frame,opp.cells⟩⟩
  intro i
  unfold moved
  split
  · exact .inr ⟨x,area.root,rfl⟩
  · exact a.cells i
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {P : Word → Prop} {x d : Word} {s t : MachineState} {l : Tree}
    {b : Bool} {y : RowLabel}

theorem Pool.disjoint (pool : Pool P) (cell : LinkCell P d) (hx : P x) : Separate d x := by
  have away := (pool.link cell).2.2 x hx
  have e := pool.entry x hx
  unfold Entry at e
  have off : (8 : Word).toNat = 8 := rfl
  have pos : (x+8).toNat = x.toNat+8 := BitVec.toNat_add_of_lt (by omega)
  constructor <;> intro eq <;> have := congrArg BitVec.toNat eq <;> omega

theorem Pool.tag (pool : Pool P) (cell : LinkCell P d) (hx : P x) (ne : d ≠ x+28) :
    alignToDword (x+24) ≠ alignToDword d := by
  have e := pool.entry x hx
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (alignToDword (x+24)).toNat = x.toNat+24 := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  intro eq
  rw [eq] at pos
  rcases cell with ⟨_,_,away⟩|⟨q,hq,rfl⟩
  · have := away x hx
    omega
  have f := pool.entry q hq
  unfold Entry at f
  have link : (28 : Word).toNat = 28 := rfl
  rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)] at pos
  have same : q = x := BitVec.eq_of_toNat_eq (by omega)
  exact ne (congrArg (· + 28) same)

theorem Inserted.newTag (ins : Inserted (.owner l) s t d)
    (pool : Pool P) (cell : LinkCell P d) (hx : P x) (ne : d ≠ x+28)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) (data : Record s x y) :
    Record (raised ((Site.owner l).returned t)) x y ∧
    Append.pointer (raised ((Site.owner l).returned t)) (x+24) = Append.pointer s (x+24) := by
  have frame := ins.treeFrame pool cell node
  constructor
  · unfold Record
    rw [frame.first x hx,frame.second x hx]
    exact data
  have e := pool.entry x hx
  unfold Entry at e
  have off : (24 : Word).toNat = 24 := rfl
  have pos : (alignToDword (x+24)).toNat = x.toNat+24 := by
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  have low : alignToDword (x+24) ≠ alignToDword (t.getReg .x4+4) := by
    rw [ins.regs .x4 (by decide),node]
    have near : (alignToDword ((Site.owner l).childFrame b+4)).toNat < 0x104000 := by
      cases l <;> cases b <;> decide
    intro eq
    rw [eq] at pos
    omega
  have keep : (raised ((Site.owner l).returned t)).getMem (alignToDword (x+24)) =
      s.getMem (alignToDword (x+24)) := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem _ = _
    refine Eq.trans (b := t.getMem (alignToDword (x+24))) ?_ ?_
    · exact MachineState.getMem_setMem_ne low
    · exact (congrFun ins.mem _).trans (MachineState.getMem_setMem_ne (pool.tag cell hx ne))
  unfold Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep]
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
variable {P : Word → Prop} {s : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt : Word} {ps qs : Fin 128 → List Word}
    {ends other : Fin 128 → Word} {j : Nat} {k : Fin 128} {y : RowLabel}

theorem Planted.append (a : Planted P l p s b (xs.take j) base ps ends)
    (opp : Planted P l p s (!b) ys alt qs other) (pool : Pool P) (h : Hash)
    (fresh : NewEntry (rowTag 0) xs j y) (key : k = rowTag 0 y)
    (pc : s.pc = (Site.owner l).insertPC) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (near : Append.parent s = s.getReg .x6) (lazy : s.getReg .x7 = 0)
    (index : s.getReg .x16 = BitVec.ofNat 64 k.val)
    (reg : Encodes y (s.getReg .x13) (s.getReg .x15))
    (pend : Append.Pending s (ends k) (s.getReg .x8))
    (data : Record s (s.getReg .x8) y)
    (tag : Append.pointer s (s.getReg .x8+24) = BitVec.ofNat 64 k.val)
    (tree : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8))
    (area : Allocated P s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8))
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (distinct : ∀ i, ends k ≠ other i) :
    ∃ t n, Prefix image h ownerStop s ((Site.owner l).returned t) n ∧ n ≤ 2571 ∧
      Inserted (.owner l) s t (ends k) ∧
      let u := raised ((Site.owner l).returned t)
      Planted P l p u b (xs.take (j+1)) base (added ps k (s.getReg .x8))
        (moved ends k (s.getReg .x8)) ∧
      Planted P l p u (!b) ys alt qs other ∧
      EntryTree u (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8) ∧
      Record u (s.getReg .x8) y ∧
      Append.pointer u (s.getReg .x8+24) = BitVec.ofNat 64 k.val := by
  have ptr : Append.bucket s = head base k := by
    rw [Append.bucket,node,a.ptr,index]
    rfl
  have low : (alignToDword (s.getReg .x4+4)).toNat < (Site.owner l).floorAddr := by
    rw [node]
    cases l <;> cases b <;> decide
  have e := pool.entry _ area.root
  have room : Room (Site.owner l).floorAddr (s.getReg .x8) :=
    ⟨e.1,e.2.1.trans (by decide)⟩
  have cell := a.cells k
  have apart : ∀ i, ∀ w ∈ ps i ++ [s.getReg .x8], Separate (ends k) w := by
    intro i w hw
    apply pool.disjoint cell
    rcases List.mem_append.mp hw with old|last
    · exact (a.trees i w old).2.root
    · rw [List.mem_singleton.mp last]
      exact area.root
  obtain ⟨t,n,path,bound,ins,left,right⟩ := a.bank.dual opp.bank h pc
    (by rw [node]; exact child_span _ _) near lazy low ptr key fresh.fresh
    (by rw [key]; exact fresh.cap) reg pend data room space apart distinct
    (fun i w hw => pool.disjoint cell (opp.trees i w hw).2.root)
  obtain ⟨bank,peer⟩ := a.replant opp pool node ins tree area left right
  obtain ⟨record,label⟩ := ins.newTag pool cell area.root pend.apart node data
  rw [← fresh.append] at bank
  exact ⟨t,n,path,bound,ins,bank,peer,((ins.treeFrame pool cell node).move tree area).1,
    record,label.trans tag⟩
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
def TwoBanks (P : Word → Prop) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (xs ys : List RowLabel) :=
  ∃ base ps ends alt qs peer, Planted P l p s b xs base ps ends ∧
    Planted P l p s (!b) ys alt qs peer ∧ ∀ i j, ends i ≠ peer j

def RootBanks (P : Word → Prop) (l : Tree) (p : Place) (xs ys : List RowLabel)
    (k : Nat) (s : MachineState) :=
  TwoBanks P l p s true (xs.take ((k+1)/2)) (ys.take (k/2))

variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt x : Word} {ps qs : Fin 128 → List Word}
    {ends peer : Fin 128 → Word} {k : Fin 128} {j : Nat}

theorem TwoBanks.swap (a : TwoBanks P l p s b xs ys) : TwoBanks P l p s (!b) ys xs := by
  obtain ⟨u,r,d,v,q,e,left,right,apart⟩ := a
  exact ⟨v,q,e,u,r,d,right,by simpa only [Bool.not_not] using left,fun i j => Ne.symm (apart j i)⟩

theorem TwoBanks.move (a : TwoBanks P l p s b xs ys) (pool : Pool P)
    (out : Boundary (.owner l) s t) (fixed : Fixed s t) : TwoBanks P l p t b xs ys := by
  obtain ⟨u,r,d,v,q,e,left,right,apart⟩ := a
  exact ⟨u,r,d,v,q,e,left.move pool out fixed,right.move pool out fixed,apart⟩

theorem TwoBanks.update (a : Planted P l p s b xs base (added ps k x) (moved ends k x))
    (opp : Planted P l p s (!b) ys alt qs peer)
    (apart : ∀ i j, ends i ≠ peer j) (space : ∀ i, peer i ≠ x+28) :
    TwoBanks P l p s b xs ys := by
  refine ⟨_,_,_,_,_,_,a,opp,?_⟩
  intro i r
  unfold moved
  split
  · exact Ne.symm (space r)
  · exact apart i r

theorem RootBanks.even : RootBanks P l p xs ys (2*j) s ↔
    TwoBanks P l p s true (xs.take j) (ys.take j) := by
  rw [RootBanks,show (2*j+1)/2 = j by omega,show 2*j/2 = j by omega]

theorem RootBanks.odd : RootBanks P l p xs ys (2*j+1) s ↔
    TwoBanks P l p s false (ys.take j) (xs.take (j+1)) := by
  rw [RootBanks,show (2*j+1+1)/2 = j+1 by omega,show (2*j+1)/2 = j by omega]
  exact ⟨fun a => a.swap,fun a => a.swap⟩
end

end Alias29.U2752.LogHeads.Bucket.Site
