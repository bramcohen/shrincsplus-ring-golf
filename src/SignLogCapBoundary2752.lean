import SignLogCapReach2752
import SignLogCapBankBase2752
import SignLogOwnerTraversal2752

namespace Alias29.U2752.LogHeads.Bucket.Site
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (stateAddr)
variable {s t u : MachineState} {z : Site} {base : Word} {tag : RowLabel → Fin 128}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word} {xs : List RowLabel}
    {y : RowLabel} {b : Bool}

theorem Bank.after (a : Bank z s base tag ps ends xs) (keep : Protected z s t)
    (root : s.getReg .x4 = z.rootAddr) (exit : Advanced z t u) :
    Bank z u base tag ps ends xs := by
  apply a.move
  intro q hq
  have safe : z.safe q := by
    cases z <;> simp only [floorAddr,Site.safe] at hq ⊢ <;> omega
  have ne : q ≠ z.rootAddr+24 := by
    intro eq
    rw [eq] at hq
    cases z <;> simp only [floorAddr,rootAddr] at hq <;> exact absurd hq (by decide)
  have addr : stateAddr t = z.rootAddr+24 := congrArg (· + 24) (keep.node.trans root)
  exact (exit.keep q (by rw [addr]; exact ne)).trans (keep.keep q safe ne)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Outside)
open Signer.Scan.Stores.OwnerOffer.Callback (Away)
open Signer.Scan.Attached.Route (OwnerInputs)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {h : Hash} {b : Bool} {y x : RowLabel} {d : Word} {l : Tree}
    {s t start u : MachineState} {ps qs : List Word} {xs ys : List RowLabel}

def fixedAddr (q : Word) : Prop :=
  q.toNat < 0x18f8 ∨ (0x1900 ≤ q.toNat ∧ q.toNat < 0x1928) ∨
    (0x70000 ≤ q.toNat ∧ q.toNat < 0x100000) ∨ 0x104000 ≤ q.toNat

def Fixed (s t : MachineState) : Prop :=
  ∀ q, fixedAddr q → t.getMem q = s.getMem q

theorem Fixed.inputs (a : Fixed s t) : OwnerInputs s t :=
  fun q bound => a q (by unfold fixedAddr; omega)

theorem Routed.fixed (go : Routed (.owner l) s u b y x ps d xs)
    (node : s.getReg .x4 = 0x101040) : Fixed s u := by
  obtain ⟨_,_,_,mem,_⟩ := go.rest
  have addr : alignToDword (Scan.cur s) = 0x101058 := by
    unfold Scan.cur
    rw [node]
    rfl
  intro q bound
  refine (congrFun mem q).trans (MachineState.getMem_setMem_ne ?_)
  intro e
  rw [e,addr] at bound
  exact absurd bound (by unfold fixedAddr; decide)

structure Remaining (start s : MachineState) (ps qs : List Word) : Prop where
  fixed : Fixed start s
  ptr : s.getReg .x20 = source s
  current : s.getReg .x20 = start.getReg .x20
  subset : ∀ q ∈ qs, q ∈ ps

theorem Reach.remaining (a : Reach (.owner l) (resumed h l) b y d start ps xs s qs ys)
    (ptr : start.getReg .x20 = source start) : Remaining start s ps qs := by
  induction a with
  | initial => exact ⟨fun _ _ => rfl,ptr,rfl,fun _ hq => hq⟩
  | @next w u v t ws x rest prev scan go resume get pc ih =>
    have back := owner_returns h l u v resume ((go.regs .x7 (by decide)).trans scan.row.lazy)
    have same := go.same back scan.row scan.zone
    refine ⟨?_,get.current.trans get.same.address.symm,
      get.current.trans (same.address.trans (ih.ptr.symm.trans ih.current)),?_⟩
    · intro q bound
      refine (congrFun get.mem q).trans ((resume.1.frame q ?_ ?_).trans
        ((go.fixed scan.zone.root q bound).trans (ih.fixed q bound)))
      · unfold Away Outside
        unfold fixedAddr at bound
        refine ⟨by omega,by omega,by omega,?_⟩
        rintro rfl
        exact absurd bound (by decide)
      · rintro rfl
        exact absurd bound (by unfold fixedAddr; decide)
    · intro q hq
      apply ih.subset
      cases ws with
      | nil => exact hq
      | cons p _ => exact List.mem_cons_of_mem p hq
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Stores.OwnerOffer (Entry Pair regs)
open PathWire (OwnerCells words Linked MenuLinks InMenu)
open Reveal.Opening (Row half quarter record)
open Reveal (atN lowerValue)
open OwnerFinish (bank ReadCells)
open Attached.Route.HeadTrail (Opening)
variable {s t : MachineState} {k : Fin 4} {r : ℕ} {x : Word}

private theorem entryCell (e : Entry x) (i : Word) (hi : i.toNat ≤ 16) :
    fixedAddr (x+i) := by
  unfold Entry at e
  right; right; right
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Fixed.cells (a : Fixed s t) (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) (links : Linked k r s)
    (pair : Pair (regs s)) : OwnerCells k r s t := by
  refine ⟨left,right,?_,?_⟩
  · intro j hj
    exact a _ (entryCell (links.both pair (j := j+1) hj).1 _ (by decide))
  · intro j hj
    have e := (links.both pair hj).2
    rw [words,words,a _ (.inr (.inr (.inr e.1))),a _ (entryCell e 8 (by decide))]



def openingAddr (base q : Word) :=
  q.toNat < 0x18f8 ∨ (0x80000 ≤ q.toNat ∧ q.toNat < 0x100000) ∨
    0x800000 ≤ q.toNat ∨ q = base+16

def OpeningMemory (s t : MachineState) :=
  ∀ q, openingAddr (s.getReg .x17) q → t.getMem q = s.getMem q

private theorem menuCell {base : Word} (e : InMenu x) (i : Word) (hi : i.toNat ≤ 48) :
    openingAddr base (x+i) := by
  unfold InMenu at e
  right; left
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

private theorem OpeningMemory.recordEq (a : OpeningMemory s t) (e : InMenu x) :
    record t x = record s x := by
  rw [record,record,a _ (menuCell e 24 (by decide)),a _ (menuCell e 32 (by decide)),
    a _ (menuCell e 40 (by decide))]

theorem OpeningMemory.bankEq (a : OpeningMemory s t) (j : Fin 21) (d : Fin 54) :
    lowerValue t (bank j d) = lowerValue s (bank j d) := by
  have pos : (bank j d).toNat = 0x800000 + 24*(54*j.val + d.val) := by
    rw [bank,atN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have extra (i : Word) (hi : i.toNat ≤ 16) : openingAddr (s.getReg .x17) (bank j d + i) := by
    right; right; left
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  rw [lowerValue,lowerValue,a _ (.inr (.inr (.inl (by omega)))),
    a _ (extra 8 (by decide)),a _ (extra 16 (by decide))]

private theorem OpeningMemory.childEq (a : OpeningMemory s t) (r : Row) (b : Bool)
    (e : (r = .half ∧ x = s.getReg .x17 ∧ Entry x) ∨ (r = .quarter ∧ InMenu x)) :
    r.child t x b = r.child s x b := by
  rw [Row.child,Row.child,WordMem.getWord32_eq,WordMem.getWord32_eq,a]
  have small : (if b then (4 : Word) else 0).toNat ≤ 4 := by cases b <;> decide
  rcases e with ⟨rfl,base,valid⟩|⟨rfl,valid⟩
  · unfold Entry at valid
    have sixteen : (16 : Word).toNat = 16 := rfl
    have offset : (signExtend12 Row.half.offset).toNat = 16 := rfl
    right; right; right
    rw [← base]
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,Row.addr,BitVec.toNat_add,BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_add_of_lt (by omega)]
    omega
  · unfold InMenu at valid
    have offset : (signExtend12 Row.quarter.offset).toNat = 48 := rfl
    right; left
    rw [alignToDword_toNat,Row.addr,BitVec.toNat_add,BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem OpeningMemory.reads (a : OpeningMemory s t) (root : t.getReg .x17 = s.getReg .x17)
    (e : Entry (s.getReg .x17)) (menu : MenuLinks s) : ReadCells s t 0 := by
  refine ⟨root,?_,fun b => a.childEq _ b (.inl ⟨rfl,rfl,e⟩),
    fun b => a.childEq _ b (.inr ⟨rfl,menu.halves _⟩),?_,?_,?_,?_⟩
  · intro r
    rw [MachineState.getByte,a _ (by cases r <;> unfold openingAddr <;> left <;> decide)]
    rfl
  · rintro _ rfl
    exact a.recordEq (menu.halves _)
  · rintro _ rfl
    exact a.recordEq (menu.quarters _)
  · have q : InMenu (quarter s) := menu.quarters _
    unfold InMenu at q
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,a]
    right; left
    have fortyEight : (48 : Word).toNat = 48 := rfl
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  · intro i
    exact a.bankEq i ⟨53 - Stores.OwnerOffer.Callback.decoded 0 i,by omega⟩

theorem OpeningMemory.opening (a : OpeningMemory s t) (root : t.getReg .x17 = s.getReg .x17)
    (e : Entry (s.getReg .x17)) (menu : MenuLinks s) (data : Opening s) :
    MenuLinks t ∧ Opening t := by
  have read := a.reads root e menu
  refine ⟨read.menu menu,?_,?_,?_,?_⟩
  · rw [read.opening.first]
    exact data.halfMark
  · rw [read.opening.second]
    exact data.quarterMark
  · rw [read.opening.nonce]
    exact data.nonce
  · intro j d
    rw [a.bankEq j d]
    exact data.choices j d

theorem Fixed.opening (a : Fixed s t) (root : t.getReg .x17 = s.getReg .x17)
    (e : Entry (s.getReg .x17)) (menu : MenuLinks s) (data : Opening s) :
    MenuLinks t ∧ Opening t := by
  have same : OpeningMemory s t := by
    intro q hq
    apply a
    rcases hq with low|mid|high|rfl
    · exact .inl low
    · unfold fixedAddr; omega
    · unfold fixedAddr; omega
    · exact entryCell e _ (by decide)
  exact same.opening root e menu data
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.OwnerOffer (Entry Pair regs Tree query)
open Stores.OwnerOffer.Callback (status)
open PathWire (profile ownerRow observed)
open OwnerCodec (tip)
open LogCap.OwnerPass (Context Selection)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
variable {s t : MachineState} {p : Place} {a : BitVec 256}

theorem Fixed.selection (fixed : Fixed s t) (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) (pair : Pair (regs t))
    (sourceData : Selection p a s) : Selection p a t := by
  let k := profile p
  let r := ownerRow a k
  have initial : Pair (regs s) := by
    change Entry (s.getReg .x17) ∧ Entry (s.getReg .x18)
    rw [← left,← right]
    exact pair
  obtain ⟨links,menu,siblings,data⟩ := sourceData
  have cells := fixed.cells left right links initial
  have kept : Fixed (tip r (observed k r s) s) (tip r (observed k r t) t) :=
    fun q hq => fixed q hq
  have root : (tip r (observed k r t) t).getReg .x17 =
      (tip r (observed k r s) s).getReg .x17 := by
    change OwnerPath.chosen r 0 (observed k r t) = OwnerPath.chosen r 0 (observed k r s)
    rw [cells.pairs]
  have e : Entry ((tip r (observed k r s) s).getReg .x17) :=
    (links.both initial (j := 0) (Nat.zero_le _)).1
  obtain ⟨same,opens⟩ := kept.opening root e menu data
  refine ⟨cells.linked links,same,?_,opens⟩
  intro q hq
  rw [cells.nodes q hq]
  exact siblings q hq

def pairState (s : MachineState) (w : Word × Word) :=
  (s.setReg .x17 w.1).setReg .x18 w.2

variable {h : Hash} {b : Bool} {y : RowLabel} {d : Word} {l : Tree}
    {ps : List Word} {xs : List RowLabel} {c : Fin (newCT 0)} {sa : Salt}

theorem selects_of_partners (ptr : s.getReg .x20 = source s) (ctx : Context p a sa s)
    (all : ∀ q ∈ ps, Selection p a (pairState s (ordered b q (s.getReg .x20)))) :
    Selects h l p c b y d s ps xs (fun u => Context p a sa u ∧
      (status u (h (query u)) = 1 → Selection p a u)) := by
  intro w qs x ys seen scan frame u go kept
  have rem := seen.remaining ptr
  have step := go.fixed frame.node
  have fixed : Fixed s u := fun q hq => (step q hq).trans (rem.fixed q hq)
  refine ⟨ctx.move fixed.inputs,?_⟩
  intro _
  obtain ⟨q,tail,eq,_,pair,_⟩ := go.rest
  rw [rem.current] at pair
  have member := rem.subset q (by rw [eq]; exact List.mem_cons_self ..)
  have transfer : Fixed (pairState s (ordered b q (s.getReg .x20))) u :=
    fun addr ok => fixed addr ok
  exact transfer.selection (congrArg Prod.fst pair) (congrArg Prod.snd pair)
    kept.ready.valid (all q member)
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry count)
open SignerLog.Scan.OfferWire (FieldsAt)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (stateAddr)
structure Control (l : Tree) (p : Place) (c : Fin (newCT 0)) (s : MachineState) : Prop where
  node : s.getReg .x4 = 0x101040
  ctrl : s.getReg .x3 = 0x100000
  base : s.getReg .x2 = 0x18d0
  link : s.getMem 0x100000 = l.link
  table : Signer.OfferZero.Table s
  fields : FieldsAt s p
  carry : (s.getMem 0x18f0).toNat = c.val
  more : count s ≠ 0
  twins : s.getReg .x26 = 0

variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {s t : MachineState} {ps : List Word}

theorem OwnerFrame.control (f : OwnerFrame l p c s ps) : Control l p c s :=
  ⟨f.node,f.ctrl,f.base,f.link,f.table,f.fields,f.carry,f.more,f.twins⟩

theorem Control.move (a : Control l p c s)
    (node : t.getReg .x4 = s.getReg .x4)
    (regs : RegsPreserved (.x1 :: TopSeek.scratch) s t)
    (keep : ∀ q, q ≠ 0x101058 → t.getMem q = s.getMem q) : Control l p c t := by
  refine ⟨node.trans a.node,(regs .x3 (by decide)).trans a.ctrl,
    (regs .x2 (by decide)).trans a.base,(keep _ (by decide)).trans a.link,
    ?_,?_,?_,?_,(regs .x26 (by decide)).trans a.twins⟩
  · intro k hk j hj
    have addr := Signer.OfferZero.ptr_nat hk hj
    rw [keep _ (fun h => by rw [h] at addr; change 0x101058 = _ at addr; omega)]
    exact a.table k hk j hj
  · constructor
    · rw [keep _ (by decide)]
      exact a.fields.pos
    · intro i
      rw [keep _ (by fin_cases i <;> decide)]
      exact a.fields.digitAt i
  · rw [keep _ (by decide)]
    exact a.carry
  · have eq : count t = count s := by
      unfold count
      rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep _ (by decide)]
    rw [eq]
    exact a.more

theorem Control.frame (a : Control l p c s) (get : Reload s t)
    (current : Entry (source s)) (others : ∀ q ∈ ps, Entry q) :
    OwnerFrame l p c t ps := by
  have f : Control l p c t := a.move get.node
    (fun r hr => get.regs r (fun e => hr (List.mem_cons_of_mem _ e)))
    (fun q _ => congrFun get.mem q)
  refine ⟨f.node,f.ctrl,f.base,f.link,f.table,f.fields,f.carry,f.more,?_,others,f.twins⟩
  rw [show t.getReg .x20 = source s from get.current]
  exact current

theorem Control.exit (a : Control l p c s) (adv : Advanced (.owner l) s t) :
    Control l p c t ∧ Fixed s t := by
  have addr : stateAddr s = 0x101058 := by
    unfold stateAddr
    rw [a.node]
    rfl
  have keep : ∀ q, q ≠ 0x101058 → t.getMem q = s.getMem q :=
    fun q ne => adv.keep q (by rw [addr]; exact ne)
  refine ⟨a.move adv.frame adv.regs keep,?_⟩
  intro q hq
  apply keep
  rintro rfl
  exact absurd hq (by unfold fixedAddr; decide)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (field)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
structure Boundary (z : Site) (s t : MachineState) : Prop where
  pc : t.pc = z.seek
  node : t.getReg .x4 = z.rootAddr
  ref : t.getReg .x4 = t.getReg .x6
  mode : t.getReg .x7 = 0
  twins : t.getReg .x26 = 0
  clear : TopSeek.field t 28 = 0
  next : (TopSeek.field t 24).toNat = (TopSeek.field s 24).toNat + 1
  keep : ∀ q, z.safe q → q ≠ z.rootAddr+24 → t.getMem q = s.getMem q

variable {z : Site} {s t w u : MachineState} {b : Bool} {y : RowLabel}

theorem Protected.boundary (a : Protected z s w) (node : s.getReg .x4 = z.rootAddr)
    (row : RootRow w b y) (zero : w.getReg .x26 = 0)
    (advance : Advanced z w t) (small : (TopSeek.field s 24).toNat+1 < 2^32) : Boundary z s t := by
  obtain ⟨root,clear,next,keep⟩ := a.exit node advance small
  exact ⟨advance.pc,root,advance.frame.trans
    (row.root.trans (advance.regs .x6 (by decide)).symm),
    (advance.regs .x7 (by decide)).trans row.lazy,
    (advance.regs .x26 (by decide)).trans zero,clear,next,keep⟩

theorem Boundary.high (a : Boundary z s t) : FixedFrom z.floorAddr s t := by
  intro q hq
  apply a.keep
  · cases z <;> simp only [floorAddr,Site.safe] at hq ⊢ <;> omega
  · rintro rfl
    cases z <;> simp only [floorAddr,rootAddr] at hq <;> exact absurd hq (by decide)

theorem Boundary.before (a : Boundary z s t) (get : Reload u s) : Boundary z u t :=
  ⟨a.pc,a.node,a.ref,a.mode,a.twins,a.clear,by rw [a.next,get.same.bit],
    fun q safe ne => (a.keep q safe ne).trans (congrFun get.mem q)⟩

variable {l : Tree} {p : Place} {c : Fin (newCT 0)} {h : Hash} {d : Word}
    {ps : List Word} {xs : List RowLabel} {reserve budget : ℕ}

theorem OwnerBlock.boundary
    (a : OwnerBlock h l p c b y d s ps xs (18+reserve) (u,budget) [])
    (root : s.getReg .x4 = 0x101040) (ptr : s.getReg .x20 = source s)
    (small : (TopSeek.field s 24).toNat+1 < 2^32) :
    ∃ t i, Prefix image h ownerStop u t i ∧ i+reserve ≤ budget ∧
      pad t = pad u ∧ slots t = slots u ∧ Boundary (.owner l) s t ∧
      Control l p c t ∧ Fixed s t := by
  obtain ⟨w,qs,t,i,path,room,refusals,credit,seen,scan,frame,adv⟩ := a.next
  have area := seen.protectedArea (owner_returns h l)
  obtain ⟨control,keep⟩ := frame.control.exit adv
  have first := seen.remaining ptr
  exact ⟨t,i,path,room,refusals,credit,area.boundary root scan.row frame.twins adv small,
    control,fun q hq => (keep q hq).trans (first.fixed q hq)⟩
end

end Alias29.U2752.LogHeads.Bucket.Site
