import SignLogCapChildMatched2752
import SignLogAppendSite2752
import SignLogCapChildRange2752
import SignLogCapPairPartner2752
import SignLogCapChildExtend2752
import SignLogCapChildControl2752
import SignLogCapChildReady2752
import SignLogCapTailWord2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Lower (children)
open Uniform2752.GiveUp.LogRows.Orders (nodup_ne_prior)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
variable {s t u : MachineState} {a : BitVec 256} {n m i : Nat} {b : Word}

theorem noPairTwin {xs : List RowLabel} (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), Record s (HT3.Matched.old s j) (xs[j]'(lt_trans hj live)))
    (current : decoded a = xs[n]) : ∀ j < n, ¬ HT3.Matched.equal s a j := by
  intro j hj same
  have enc := pairLimbs a
  rw [current,← same.1,← same.2] at enc
  exact nodup_ne_prior ok hj live (Encodes.unique (older j hj) enc)

theorem pairClear (out : OwnerMatched.Inserted b i s u a n m) (agree : Agree u t)
    (noneFound : ∀ j < n, ¬ HT3.Matched.equal s a j) (zero : s.getReg .x26 = 0) :
    t.getReg .x26 = 0 ∧ extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 := by
  rw [agree.regs .x26 (by decide) (by decide),agree.getMem]
  rcases out.twins with ⟨_,x26,cell⟩ | ⟨j,hj,_,same,_⟩
  · exact ⟨x26.trans zero,cell⟩
  · exact False.elim (noneFound j hj same)

theorem pairOutput (out : OwnerMatched.Inserted b i s u a n m) (agree : Agree u t)
    (left : (s.getReg .x17).toNat < 2^32) (right : (s.getReg .x18).toNat < 2^32) :
    Record t (TopHash.slot s) (decoded a) ∧
      children t (TopHash.slot s) = (s.getReg .x17,s.getReg .x18) ∧
      (extractWord32 (t.getMem (TopHash.slot s+24)) 0).toNat = a.toNat % 2^120 % m := by
  have widen {p : Word} (small : p.toNat < 2^32) : (p.truncate 32).zeroExtend 64 = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]
  refine ⟨?_,?_,?_⟩
  · rw [Record,agree.getMem,agree.getMem,out.record.lo,out.record.hi]
    exact pairLimbs a
  · simp only [children,agree.getMem,out.record.left,out.record.right,widen left,widen right]
  · rw [agree.getMem]
    exact out.record.label
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.PathWindow.OwnerPair (found exhausted_range)
open TopSeek (loc Span current limit label stateAddr incWord)
variable {l : Tree} {s t u : MachineState} {n : Nat}

structure RowWrite (s t : MachineState) (w : Word) : Prop where
  regs : RegsPreserved (.x1 :: TopSeek.scratch) s t
  frame : t.getReg .x4 = s.getReg .x4
  stored : t.getMem (stateAddr s) = w
  keep : ∀ a, a ≠ stateAddr s → t.getMem a = s.getMem a

theorem ToPartners.write {w : Word} (a : ToPartners s u) (b : TopSeek.Write u t w) :
    RowWrite s t w := by
  have addr : stateAddr u = stateAddr s := congrArg (· + 24) a.frame
  refine ⟨a.regs.trans b.regs (fun _ h => h) (by decide),b.frame.trans a.frame,
    addr ▸ b.stored,?_⟩
  intro p hp
  rw [b.keep _ (by rw [addr]; exact hp),MachineState.getMem,a.mem]
  rfl

def Available (s : MachineState) (j : Nat) :=
  (TopSeek.slot s j).ult (limit s) = true ∧ Span (TopSeek.slot s j) 32

def Bypassed (s : MachineState) (n : Nat) :=
  ∀ j < n, Available s j ∧ label s (current s) ≠ label s (TopSeek.slot s j)

theorem ToPartners.same (a : ToPartners s u) (j : Nat) : TopSeek.slot u j = TopSeek.slot s j := by
  rw [TopSeek.slot,a.cursor]; rfl

theorem ToPartners.present (a : ToPartners s u) (p : Available s n) : TopSeek.Present u n := by
  rw [TopSeek.Present,a.same,a.stop]; exact p

theorem ToPartners.atLabel (a : ToPartners s u) (j : Nat) :
    label u (TopSeek.slot u j) = label s (TopSeek.slot s j) := by
  rw [a.same,label,TopSeek.word,MachineState.getMem,a.mem]
  rfl

theorem ToPartners.skipped (a : ToPartners s u) (p : Bypassed s n) : TopSeek.Skipped u n := by
  intro j hj
  refine ⟨a.present (p j hj).1,?_⟩
  rw [a.tag,a.atLabel]
  exact (p j hj).2

structure RowStart (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = loc l.seek 24
  mode : s.getReg .x7 = 0
  deep : s.getReg .x4 ≠ s.getReg .x6
  partner : Span (s.getReg .x8) 64
  drawn : Span (s.getReg .x9) 64
  active : Span (current s) 32
  frame : Span (s.getReg .x4) 64

theorem RowStart.hit (r : RowStart l s) (h : Hash) (no : Bypassed s n) (p : Available s n)
    (eq : label s (current s) = label s (TopSeek.slot s n)) :
    ∃ t, Prefix image h ownerStop s t (4*n+22) ∧ t.pc = loc l.seek 90 ∧
      RowWrite s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((TopSeek.slot s n+32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then TopSeek.slot s n else current s) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then current s else TopSeek.slot s n) := by
  obtain ⟨u,pre,pc,a⟩ := toPartners h r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,left,right⟩ := found pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (a.present p) (by rw [a.tag,a.atLabel]; exact eq)
  have write := a.write out
  rw [stateAddr,a.frame,MachineState.getMem,a.mem,a.same] at write
  rw [a.side,a.same,a.draw] at left right
  rw [show 4*n+22 = 13+(4*n+9) by omega]
  exact ⟨t,pre.trans (path.sound h).1,next,write,left,right⟩

theorem RowStart.miss (r : RowStart l s) (h : Hash) (no : Bypassed s n)
    (stop : (TopSeek.slot s n).ult (limit s) = false) :
    ∃ t, Prefix image h ownerStop s t (4*n+18) ∧ t.pc = l.seek ∧ RowWrite s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u,pre,pc,a⟩ := toPartners h r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,inc⟩ := exhausted_range pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (by rw [a.same,a.stop]; exact stop)
  have write := a.write out
  rw [incWord,stateAddr,a.frame,a.step,MachineState.getMem,a.mem] at write
  rw [a.step] at inc
  rw [show 4*n+18 = 13+(4*n+5) by omega]
  exact ⟨t,pre.trans (path.sound h).1,next,write,inc⟩
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
structure PairMemory (s t : MachineState) : Prop where
  valid : Entry (TopHash.slot s)
  mem : ∀ z : Word, (z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) →
    (z.toNat < (TopHash.slot s).toNat ∨ (TopHash.slot s).toNat+32 ≤ z.toNat) → t.getMem z = s.getMem z

variable {s t u entry : MachineState} {a : BitVec 256} {n m : Nat} {P : Word → Prop}

theorem pairMemory (fresh : HT3.Matched.Fresh s u a n m) (mem : t.mem = u.mem)
    (valid : Entry (TopHash.slot s)) : PairMemory s t := by
  obtain ⟨v,data,pos,out⟩ := fresh.saved
  refine ⟨valid,?_⟩
  intro z hp hs
  have eq : t.getMem z = u.getMem z := by unfold MachineState.getMem; rw [mem]
  exact eq.trans ((out.mem z (by rw [pos]; exact hs)).trans (data.mem z hp))

theorem PairMemory.silent (same : PairMemory s t) : Silent s t := by
  have lo := same.valid.1
  apply Silent.outside
  intro z low high
  exact same.mem z (by omega) (by omega)

theorem PairMemory.frozen (same : PairMemory s t) (fr : Frozen entry s) : Frozen entry t := by
  have lo := same.valid.1
  have hi := same.valid.2.1
  intro z hz
  exact (same.mem z (by omega) (by omega)).trans (fr z hz)

private theorem controlRange {z : Word} (hz : controlAddr z) :
    z.toNat < 0x1928 ∨ (0x28200 ≤ z.toNat ∧ z.toNat < 0x40000) ∨
    (0x70000 ≤ z.toNat ∧ z.toNat < 0x80000) ∨ 0xff6000 ≤ z.toNat ∨
    z.toNat = 0x100000 ∨ z.toNat = 0x100010 := by
  rcases hz with h|h|h|h|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · decide
  · decide

theorem PairMemory.controls (same : PairMemory s t) : ControlMemory s t := by
  have lo := same.valid.1
  have hi := same.valid.2.1
  intro z hz
  have rangeCtrl := controlRange hz
  apply same.mem <;> omega

theorem PairMemory.occupied (same : PairMemory s t)
    (prior : ∀ x, P x → Entry x ∧ (x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat)) : OccupiedFrame P s t := by
  have mem (x : Word) (hx : P x) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (x+i) = s.getMem (x+i) := by
    obtain ⟨valid,sep⟩ := prior x hx
    unfold Entry at valid
    have pos := BitVec.toNat_add_of_lt (show x.toNat + i.toNat < 2^64 by omega)
    exact same.mem _ (by omega) (by omega)
  refine ⟨same.frozen (entry := s) (fun _ _ => rfl) 4376 (.inl (by decide)),same.silent.keep,?_,fun x hx => mem x hx 8 (by decide),fun x hx => mem x hx 16 (by decide)⟩
  intro x hx
  simpa only [add_zero] using mem x hx 0 (by decide)

theorem tipControls {p : Word} {q : Hash} {f base : Nat}
    (r : Signer.OwnerMenu.Result q s u t p f base n) (e : Signer.OwnerMenu.Entry s p f base n) :
    ControlMemory s t := by
  intro z hz
  have lo := e.frame_lo
  have sep := e.apart
  have start := e.list_lo
  have stop := e.list_hi
  have own := e.owner
  have rangeCtrl := controlRange hz
  apply r.frame
  · unfold Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
    omega
  · omega
  · omega
  · intro i eq
    have range := Signer.OwnerTip.search_found eq
    omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
variable {l : Tree} {s t u : MachineState} {q : Hash} {n m : Nat} {a : BitVec 256}

theorem tipSite (l : Tree) : Signer.OwnerMenu.Site (loc l.seek 65) := by
  unfold Signer.OwnerMenu.Site; cases l <;> decide

theorem tipReturn {f base : Nat} (r : Signer.OwnerMenu.Result q s u t (loc l.seek 65) f base n)
    (e : Signer.OwnerMenu.Entry s (loc l.seek 65) f base n)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0) :
    t.pc = loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 := by
  have mem := tipControls r e
  have small := mem 4320 (by unfold controlAddr; decide)
  have ctrl : t.getMem 0x100008 = s.getMem 0x100008 := by
    have lo := e.frame_lo
    have start := e.list_lo
    have k : (0x100008 : Word).toNat = 0x100008 := rfl
    apply r.frame _ (e.outside _ (by decide)) (by omega) (by omega)
    intro i eq
    have h := (Signer.OwnerTip.search_found eq).1
    omega
  refine ⟨?_,⟨r.ports.state,r.divisor.trans ready.radix,r.ports.mode,r.ports.src,r.ports.len,
    r.ports.dst,r.position.trans small.symm,ctrl.trans (ready.ctrl.trans small.symm)⟩,
    r.saved _ (by decide),(r.saved _ (by decide)).trans mode,r.saved _ (by decide),r.saved _ (by decide)⟩
  rw [r.pc,Signer.OwnerTip.dispatch,if_pos mode]
  cases l <;> rfl

theorem readyStep (ready : ChildReady s)
    (regs : RegsPreserved (.x1 :: TopSeek.scratch) s t)
    (same : ∀ z : Word, z.toNat ≤ 0x100008 → t.getMem z = s.getMem z) : ChildReady t :=
  ⟨(regs _ (by decide)).trans ready.stack,(regs _ (by decide)).trans ready.radix,
    (regs _ (by decide)).trans ready.hash,(regs _ (by decide)).trans ready.src,
    (regs _ (by decide)).trans ready.len,(regs _ (by decide)).trans ready.dst,
    (same _ (by decide)).trans (ready.packet.trans (same _ (by decide)).symm),
    (same _ (by decide)).trans (ready.ctrl.trans (same _ (by decide)).symm)⟩

theorem RowWrite.ready {w : Word} (row : RowWrite s t w) (ready : ChildReady s)
    (lo : 0x101000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat < 0x104000) :
    ChildReady t := by
  apply readyStep ready row.regs
  intro z hz
  apply row.keep
  intro eq
  rw [eq,TopSeek.stateAddr,BitVec.toNat_add_of_lt (by change _ + 24 < _; omega)] at hz
  change _ + 24 ≤ _ at hz
  omega

theorem joinReturn (out : OwnerMatched.Inserted l.seek 90 s u a n m) (agree : Agree u t)
    (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (same : ∀ z : Word, z.toNat ≤ 0x100008 → z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat →
      t.getMem z = s.getMem z) :
    t.pc = loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = s.getReg .x6 ∧ t.getReg .x3 = s.getReg .x3 := by
  have small := same 4320 (by decide) (by decide)
  have ctrl := same 0x100008 (by decide) (by decide)
  have pos := (agree.getMem 0x2008).trans out.receipt.tree
  have regs (r : Reg) (h1 : r ≠ .x1) (h9 : r ≠ .x9) (hr : r ∉ HT3.Matched.changed) :
      t.getReg r = s.getReg r := (agree.regs r h1 h9).trans (out.regs r hr)
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_,pos.trans (ready.packet.trans small.symm),
    ctrl.trans (ready.ctrl.trans small.symm)⟩,?_,?_,?_,?_⟩
  · rw [agree.pc,out.pc,OwnerMatched.destination,if_pos mode]
  all_goals rw [regs _ (by decide) (by decide) (by decide)]
  exacts [ready.stack,ready.radix,ready.hash,ready.src,ready.len,ready.dst,mode]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Entry)
open HT3.Matched (Table old)
variable {s t u : MachineState} {n m j : Nat} {a : BitVec 256} {b : Word}

theorem deepSame (out : OwnerMatched.Inserted b j s u a n m) (agree : Agree u t)
    (table : Table s n m) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (valid : Entry (TopHash.slot s)) (z : Word)
    (range : z.toNat < 0x101000 ∨ 0x800000 ≤ z.toNat)
    (away : z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat) : t.getMem z = s.getMem z := by
  have count := table.count
  have before := table.before
  have hi := valid.2.1
  rw [agree.getMem]
  apply out.mem z away
  · rintro rfl; omega
  · omega
  · intro k hk eq
    have pos := table.old hk
    have v : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at range
    omega

theorem deepRegions {entry : MachineState} (out : OwnerMatched.Inserted b j s u a n m)
    (agree : Agree u t) (table : Table s n m) (lo : 0x101000 ≤ (s.getReg .x4).toNat)
    (valid : Entry (TopHash.slot s)) (fr : Frozen entry s) :
    Frozen entry t ∧ ControlMemory s t ∧ Silent s t := by
  have same := deepSame out agree table lo valid
  refine ⟨?_,?_,Silent.outside (fun z hz hi => same z (by omega) (by omega))⟩
  · intro z hz
    exact (same z (by omega) (by omega)).trans (fr z hz)
  · intro z hz
    rcases hz with h|h|h|h|rfl|rfl
    all_goals apply same <;> first | decide | omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Matched (old)
open Signer.Scan.Stores.OwnerOffer (Entry)
variable {s t u : MachineState} {n m j i : Nat} {a : BitVec 256} {b x : Word} {P : Word → Prop}

theorem deepOccupied (out : OwnerMatched.Inserted b j s u a n m) (agree : Agree u t)
    (heightEq : t.getMem 4376 = s.getMem 4376) (silent : Silent s t) (hi : (s.getReg .x4).toNat < 0x104000)
    (pool : Pool P) (oldSlots : ∀ k < n, P (old s k))
    (apart : ∀ x, P x → x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat) : OccupiedFrame P s t := by
  have mem (x : Word) (hx : P x) (d : Word) (hd : d.toNat ≤ 16) :
      t.getMem (x+d) = s.getMem (x+d) := by
    have valid := pool.entry x hx
    have sep := apart x hx
    unfold Entry at valid
    have pos := BitVec.toNat_add_of_lt (show x.toNat + d.toNat < 2^64 by omega)
    rw [agree.getMem]
    apply out.mem _ (by omega) (by intro eq; rw [eq] at pos; omega) (by omega)
    intro k hk eq
    have e := pool.entry _ (oldSlots k hk)
    have separate := pool.separate x hx _ (oldSlots k hk)
    unfold Entry at e
    have c : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at pos
    rcases separate with rfl|h|h <;> omega
  refine ⟨heightEq,silent.keep,?_,fun y hy => mem y hy 8 (by decide),fun y hy => mem y hy 16 (by decide)⟩
  intro y hy
  simpa only [add_zero] using mem y hy 0 (by decide)

def Held (P : Word → Prop) (s : MachineState) (i : Nat) (x : Word) :=
  EntryTree s i x ∧ Allocated P s i x ∧ LiveLeaves s i x

theorem Held.widen {Q : Word → Prop} (held : Held P s i x) (inc : ∀ z, P z → Q z) :
    Held Q s i x := by
  refine ⟨held.1,?_,held.2.2⟩
  have area := held.2.1
  clear held
  induction i generalizing x with
  | zero => exact inc x area
  | succ i ih =>
    rw [Allocated] at area ⊢
    exact ⟨inc x area.1,ih area.2.1,ih area.2.2⟩

theorem heldJoin {Q : Word → Prop} (out : OwnerMatched.Inserted b j s u a n m)
    (agree : Agree u t) (valid : Entry (TopHash.slot s)) (slot : Q (TopHash.slot s))
    (left : Held Q t i (s.getReg .x17)) (right : Held Q t i (s.getReg .x18)) :
    Held Q t (i+1) (TopHash.slot s) := by
  have l := left.1.basic.1.2.1
  have r := right.1.basic.1.2.1
  obtain ⟨data,eq,_⟩ := pairOutput out agree (by omega) (by omega)
  obtain ⟨tree,area⟩ := joined (j := i) valid slot data
    (by rw [eq]; exact ⟨left.1,left.2.1⟩) (by rw [eq]; exact ⟨right.1,right.2.1⟩)
  exact ⟨tree,area,by rw [LiveLeaves,eq]; exact ⟨left.2.2,right.2.2⟩⟩
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
