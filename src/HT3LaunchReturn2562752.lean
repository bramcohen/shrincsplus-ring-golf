import HT3LaunchRefillTable2752
import HT3LaunchRefillMatchLoaded2752
import HT3PendingScan2752
import HT3MatchedFields2752
import HT3LaunchWaiting1282752
namespace Alias29.U2752.HT3.Launch.Group
section
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z y t : MachineState}
  {k : Nat}

def refillWords (s t : MachineState) (a : BitVec 256) : Nat → Word
  | 0 => 0x3200
  | 1 => s.getMem 0x2008
  | 2 => a.extractLsb' 0 64
  | 3 => TopHash.high a
  | 4 => t.getMem 0x4bbcb8
  | 5 => t.getMem 0x4bbcc0
  | _ => 0

theorem Compared256.payload (b : Compared256 m h s z y t k) :
    let a := h (TopHash.packet (reloadWords s))
    t.getMem 0x4bbb70 = a.extractLsb' 0 64 ∧ t.getMem 0x4bbb78 = TopHash.high a := by
  obtain ⟨u,v,_,_,words,_,_,_,out⟩ := b.source.trace
  obtain ⟨_,scan,_,rest⟩ := out.twins.scan
  have keep (p : Word) (hp : p = 0x4bbb70 ∨ p = 0x4bbb78) : t.getMem p = v.getMem p := by
    rw [b.result.keep _ (by rcases hp with rfl|rfl <;> decide),
      rest _ (by rw [out.offer.frame]; rcases hp with rfl|rfl <;> decide)]
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_,_,_,stored⟩
    · exact same p
    have eq : i = 0 := by omega
    rw [stored,out.offer.slot,eq,TopTwins.slot_zero,out.offer.cursor,
      if_neg (by rcases hp with rfl|rfl <;> decide),if_neg (by rcases hp with rfl|rfl <;> decide)]
  have lo := out.offer.record.lo
  have hi := out.offer.record.hi
  rw [tipAnswer,words] at lo hi
  exact ⟨(keep _ (.inl rfl)).trans lo,(keep _ (.inr rfl)).trans hi⟩

theorem Compared256.words (b : Compared256 m h s z y t k) (a : Pair256 m t) :
    TopHash.pairWords t = refillWords s t (h (TopHash.packet (reloadWords s))) := by
  obtain ⟨lo,hi⟩ := b.payload
  funext i
  match i with
  | 0 => exact a.header
  | 1 => exact b.live.tree
  | 2 => rw [TopHash.pairWords,a.left]; exact lo
  | 3 => rw [TopHash.pairWords,a.left]; exact hi
  | 4 => rw [TopHash.pairWords,a.right]; rfl
  | 5 => rw [TopHash.pairWords,a.right]; rfl
  | _+6 => rfl
end
section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open LeafMark (Mode Runs)
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {n p : Nat}

structure PairAppend (m : Mode) (h : Hash) (t v u : MachineState) (n p : Nat) : Prop where
  table : Matched.Table t n p
  front : Runs m h t v 43 190 1
  fresh : Matched.Fresh t v (parentAnswer h t) n p
  scan : Steps m.image v (scanSteps v n) (scanSteps v n) u
  inserted : Matched.Inserted (LeafAll.caller m) t u (parentAnswer h t) n p
  record : Matched.Record t u (parentAnswer h t) p
  twins : Matched.Twins t u (parentAnswer h t) n
  pc : u.pc = loc (seek m) 18
  mode : u.getReg .x7 = 0
  tree : u.getMem 0x2008 = t.getMem 0x2008

theorem append_pair (pc : t.pc = loc (seek m) 99) (mode : t.getReg .x7 = 0)
    (ready : TopHash.PairReady t) (table : Matched.Table t n p) (h : Hash) :
    ∃ v u, PairAppend m h t v u n p := by
  have code : Matched.Blocks m.image (LeafAll.caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = TopCombine.loc (LeafAll.caller m) 206 + 136 := by
    rw [pc]; cases m <;> rfl
  have sim := ready.saved code.hash here table.space table.fit table.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = TopCombine.loc (LeafAll.caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have fresh : Matched.Fresh t v (parentAnswer h t) n p := Matched.fresh table saved
  have start : v.pc = TopCombine.loc (LeafAll.caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,steps,done⟩ := fresh.layout.lazy_run code.twins start (fresh.mode.trans mode)
  have out := Matched.insert table fresh done
  obtain ⟨record,twins⟩ := out.fields table
  refine ⟨v,u,table,path,fresh,steps,out,record,twins,?_,(out.regs _ (by decide)).trans mode,?_⟩
  · rw [out.pc,mode,Matched.destination,if_pos rfl]
    cases m <;> rfl
  obtain ⟨_,parsed,dest,entry⟩ := fresh.saved
  obtain ⟨_,scan,_,rest⟩ := done.scan
  have lo := table.space.nodeFrame.lo
  have sep := table.before
  have count := table.count
  have lim := table.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have q : (0x2008 : Word).toNat = 0x2008 := rfl
  have old : v.getMem 0x2008 = t.getMem 0x2008 := by
    rw [entry.mem _ (.inl (by rw [dest]; omega)),parsed.tree]
  rw [rest _ (by rw [fresh.frame]; intro e; rw [← e] at lo; exact absurd lo (by decide))]
  rcases scan with ⟨_,_,same⟩ | ⟨i,lt,_,_,_,mark⟩
  · exact (same _).trans old
  have pos := fresh.layout.slot_bound lt
  rw [fresh.cursor] at pos
  have far (a : Word) (l : (TopHash.start t).toNat ≤ a.toNat)
      (r : a.toNat ≤ (TopHash.slot t).toNat) : 0x2008 ≠ a+24 := by
    intro eq
    have n24 : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at q
    omega
  rw [mark,fresh.record,if_neg (far _ (by omega) le_rfl),
    if_neg (far _ (by omega) (by omega)),old]

theorem PairAppend.run (b : PairAppend m h t v u n p) :
    Runs m h t u (43 + scanSteps v n) (190 + scanSteps v n) 1 :=
  LeafAll.join b.front (LeafAll.steps b.scan)

theorem PairAppend.keep (b : PairAppend m h t v u n p) (q : Word)
    (ne : q ≠ t.getReg .x4) (low : 0x2060 ≤ q.toNat)
    (away : q.toNat < (TopHash.start t).toNat ∨ (TopHash.slot t).toNat+32 ≤ q.toNat) :
    u.getMem q = t.getMem q :=
  PendingRead.insertion_keeps b.table b.inserted q (.inr low) ne away

theorem PairAppend.price (b : PairAppend m h t v u 1 p) :
    scanSteps v 1 =
      if t.getMem (TopHash.start t) ≠ (parentAnswer h t).extractLsb' 0 64 then 9
      else if t.getMem (TopHash.start t+8) ≠ TopHash.high (parentAnswer h t) then 11 else 12 := by
  obtain ⟨_,data,pos,e⟩ := b.fresh.saved
  have count := b.table.count
  have node := b.table.space.nodeFrame.lo
  have lo := b.table.before
  have upper := b.table.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have eight : (8 : Word).toNat = 8 := rfl
  have next : (TopHash.start t + 8).toNat = (TopHash.start t).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt (by omega),eight]
  rw [scanSteps,TopTwins.scanCost,TopTwins.scanCost,TopTwins.missCost,TopTwins.slot_zero,
    b.fresh.cursor,b.fresh.low,b.fresh.highWord,e.mem _ (.inl (by rw [pos]; omega)),
    e.mem _ (.inl (by rw [pos]; omega)),data.mem _ (.inr (by omega)),data.mem _ (.inr (by omega))]
  split_ifs <;> first | rfl | tauto

theorem PairAppend.cost (b : PairAppend m h t v u 1 p) :
    scanSteps v 1 = 9 ∨ scanSteps v 1 = 11 ∨ scanSteps v 1 = 12 := by
  rw [b.price]
  split_ifs <;> simp
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Frames (addr)
open LeafMark (Mode)
variable {m : Mode} {h : Hash} {s z x y t v u : MachineState}
  {k n p : Nat} {w : List Word}

theorem PairAppend.live (b : PairAppend m h t v u n p) (a : LiveHeap s t w)
    (changed : t.getReg .x4 ∈ w) (bound : 0xb2010 ≤ (TopHash.start t).toNat) :
    LiveHeap s u w := by
  refine ⟨b.tree.trans a.tree,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (a.regs i hi)
    simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact b.inserted.regs _ (by decide)
  · intro q lo hi ne
    exact (b.keep q (by rintro rfl; exact ne changed) (by omega) (.inl (by omega))).trans
      (a.keep q lo hi ne)

structure Return256 (m : Mode) (h : Hash) (s t v u : MachineState) : Prop where
  input : Pair256 m t
  words : TopHash.pairWords t = refillWords s t (h (TopHash.packet (reloadWords s)))
  append : PairAppend m h t v u 1 1
  start : word u (addr 256) 0 = 0x48f450
  finish : (word u (addr 256) 4).toNat = 0x48f490
  step : word u (addr 256) 24 = 2
  cursor : word u (addr 256) 28 = 0x4bbcd8
  zero : label u 0x48f470 = 0
  waiting : Waiting128 u
  resume : LeftReturn m u 128 0x48f470 0x48f7f8
  live : LiveHeap s u refilledWrites
  marks : ∀ q, Retained.Bank q → u.getMem q = t.getMem q

theorem Compared256.append (b : Compared256 m h s z y t k) (a : Pair256 m t)
    (prior : Prepared m h s x z) : ∃ v u, Return256 m h s t v u := by
  obtain ⟨v,u,out⟩ := append_pair a.pc a.mode a.ready a.table h
  have frame := (out.inserted.regs .x4 (by decide)).trans a.frame
  have keep (q : Word) (ne : q ≠ addr 256) (low : 0x2060 ≤ q.toNat)
      (far : q.toNat < 0x48f450 ∨ 0x48f490 ≤ q.toNat) : u.getMem q = t.getMem q := by
    apply out.keep q (by rw [a.frame]; exact ne) low
    rw [a.start,a.slot]
    exact far
  have waiting : Waiting128 u := by
    apply (b.waiting prior).move
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> exact keep _ (by decide) (by decide) (by decide)
  have start : word u (addr 256) 0 = 0x48f450 := by
    have e := out.inserted.startEq.trans a.start
    rw [TopHash.start,frame] at e
    exact e
  have parent : field u 20 = addr 128 := by
    rw [field,frame,word,keep _ (by decide) (by decide) (by decide)]
    have e := a.parent
    rw [TopHash.parent,a.frame] at e
    exact e
  refine ⟨v,u,a,b.words a,out,start,?_,?_,?_,?_,waiting,
    ⟨out.pc,out.mode,frame,parent,waiting.step,?_,waiting.right,
      by unfold slotOK; decide,by unfold slotOK; decide,by decide⟩,
    out.live b.live (by rw [a.frame]; unfold refilledWrites; decide) (by rw [a.start]; decide),?_⟩
  · have e := out.inserted.endEq
    rw [TopHash.slot,frame,a.slot] at e
    exact e
  · rw [word,keep _ (by decide) (by decide) (by decide)]; exact a.step
  · rw [word,keep _ (by decide) (by decide) (by decide)]; exact a.cursor
  · have e := out.record.label
    rw [a.slot,Nat.mod_one] at e
    have zero : extractWord32 (u.getMem (0x48f470+24)) 0 = 0 := BitVec.eq_of_toNat_eq e
    exact congrArg (BitVec.zeroExtend 64) zero
  · change word u (addr 256) 0 + 32 = _
    rw [start]; rfl
  · intro q bank
    have lo := bank.1
    exact keep q (by rintro rfl; exact absurd lo (by decide)) (by omega) (.inr (by omega))

theorem Return256.record (a : Return256 m h s t v u) :
    u.getMem 0x48f470 = (parentAnswer h t).extractLsb' 0 64 ∧
    u.getMem 0x48f478 = TopHash.high (parentAnswer h t) ∧
    extractWord32 (u.getMem 0x48f480) 0 = 0x4bbb70 ∧
    extractWord32 (u.getMem 0x48f480) 1 = 0x4bbcb8 ∧ label u 0x48f470 = 0 := by
  obtain ⟨lo,hi,left,right,_⟩ := a.append.record
  rw [a.input.slot] at lo hi left right
  rw [a.input.left] at left
  rw [a.input.right] at right
  exact ⟨lo,hi,left,right,a.zero⟩

theorem Return256.flags (a : Return256 m h s t v u) :
    (¬ Matched.equal t (parentAnswer h t) 0 ∧ u.getReg .x26 = t.getReg .x26 ∧
      extractWord32 (u.getMem 0x48f488) 1 = 0) ∨
    (Matched.equal t (parentAnswer h t) 0 ∧ u.getReg .x26 = 1 ∧
      extractWord32 (u.getMem 0x48f468) 1 = 1 ∧ extractWord32 (u.getMem 0x48f488) 1 = 1) := by
  rcases a.append.twins with ⟨miss,reg,fresh⟩ | ⟨i,hi,_,hit,reg,old,fresh⟩
  · rw [a.input.slot] at fresh
    exact .inl ⟨miss 0 (by decide),reg,fresh⟩
  have zero : i = 0 := by omega
  subst i
  rw [Matched.old,a.input.start] at old
  rw [a.input.slot] at fresh
  exact .inr ⟨hit,reg,old,fresh⟩
end
end
end Alias29.U2752.HT3.Launch.Group
