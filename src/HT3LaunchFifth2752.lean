import HT3LaunchLiveHeap2752
import HT3LaunchLiveDescent2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
section
open ShrincsGolf RiscvZkvm.Rv64
open Uniform2752.JoinLabel (Fits)
variable {m : Mode} {h : Hash} {s t u v w x : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

theorem LiveHeap.table128 (live : LiveHeap s u changes128) (r : Loaded m h seed ra sp s) :
    EmptyParent u (addr 128) (addr 64) 0x3c3030 16 ∧ u.getMem (addr 128 + 32) = 0x10003200 := by
  obtain ⟨ref,_,_,ports,x,y,heap,mem⟩ := live.installed r (by unfold changes128; decide)
  have data := heap.readback 128 (by decide) (by decide)
  have get (off : Nat) := live_word mem 128 off (by decide)
  have start : ((Frames.lists 128).truncate 32).zeroExtend 64 = 0x3c3030 := by decide +kernel
  refine ⟨⟨ports,by rw [ref]; decide,?_,?_,?_,?_,by unfold Fits; decide,?_,?_,?_,
    by decide,by decide,by decide⟩,?_⟩
  · exact (get 0 (by unfold untouched changes128; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.start).trans start)
  · exact (get 4 (by unfold untouched changes128; decide)).trans
      ((congrArg (BitVec.zeroExtend 64) data.finish).trans start)
  · exact (get 20 (by unfold untouched changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) data.parent)
  · exact (live_word mem 64 12 (by decide) (by unfold untouched changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).modulus)
  · constructor <;> decide
  · constructor <;> decide
  · constructor <;> decide
  · rw [mem _ (by unfold untouched changes128; decide)]
    exact data.header

def joinWords (header tree : Word) (left right : BitVec 256) : Nat → Word
  | 0 => header
  | 1 => tree
  | 2 => left.extractLsb' 0 64
  | 3 => TopHash.high left
  | 4 => right.extractLsb' 0 64
  | 5 => TopHash.high right
  | _ => 0

private theorem packet128 {left right : BitVec 256}
    (a : JoinedRecord u 0x48f450 0x4bbb50 0x4bbcb8 left 1)
    (b : JoinedRecord u 0x48f7f8 0x4bbe20 0x4bbf88 right 1)
    (pair : SiblingPair m u w (addr 128) 0x48f450 0x48f7f8)
    (header : u.getMem (addr 128+32) = 0x10003200) (tree : u.getMem 0x2008 = s.getMem 0x2008) :
    TopHash.pairWords w = joinWords 0x10003200 (s.getMem 0x2008) left right := by
  funext i
  match i with
  | 0 => rw [TopHash.pairWords,TopHash.header,pair.frame,pair.keep _ (by decide)]; exact header
  | 1 => exact (pair.keep _ (by decide)).trans tree
  | 2 => rw [TopHash.pairWords,pair.left,pair.keep _ (by decide)]; exact a.lo
  | 3 => rw [TopHash.pairWords,pair.left,pair.keep _ (by decide)]; exact a.hi
  | 4 => rw [TopHash.pairWords,pair.right,pair.keep _ (by decide)]; exact b.lo
  | 5 => rw [TopHash.pairWords,pair.right,pair.keep _ (by decide)]; exact b.hi
  | _+6 => rfl

def changes64 := addr 128 :: (addr 128+24) :: changes128

structure Insert128 (m : Mode) (h : Hash) (s t u w x : MachineState) : Prop where
  join : LazyJoin m h u w x (addr 128) (addr 64) 0x3c3030 0x48f450 0x48f7f8 16
  words : ∃ y i, Runs m h s y (105+i) (252+i) 1 ∧ i ≤ 14 ∧ FirstPair m s y ∧
    TopHash.pairWords w =
    joinWords 0x10003200 (s.getMem 0x2008) (parentAnswer h y) (parentAnswer h t)
  live : LiveHeap s x changes64
  marks : ∀ q, Retained.Bank q → x.getMem q = u.getMem q

theorem SecondInsertion.insert128 (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ w x, Runs m h u x 72 219 1 ∧ Insert128 m h s t u w x := by
  have live := b.live a
  obtain ⟨table,header⟩ := live.table128 r
  obtain ⟨w,x,run,j⟩ := (b.returning a).insert table (by constructor <;> decide)
    (by constructor <;> decide) h
  refine ⟨w,x,run,j,?_,live.join j (by decide),?_⟩
  · obtain ⟨y,i,path,le,pair,left⟩ := (b.pending a).record
    have right := (read_empty b.inserted b.table.slot b.pair.left b.pair.right
      b.table.ready.nodeFrame.lo).record
    exact ⟨y,i,path,le,pair,packet128 left right j.pair header live.tree⟩
  · intro q bank
    have lo := bank.1
    refine j.keep q ?_ ?_ (.inr (by omega)) (.inr ?_)
    · rintro rfl; exact absurd lo (by decide)
    · rintro rfl; exact absurd lo (by decide)
    · exact le_trans (by decide) lo
end
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {h : Hash} {s t u v w x : MachineState}
  {seed : BitVec 128} {ra sp : Word} {k : Nat}

def changes516 := (addr 64 + 24) :: changes64

theorem Insert128.ascend (a : Insert128 m h s t u w x) (r : Loaded m h seed ra sp s) :
    ∃ y, Steps m.image x 21 21 y ∧ AfterZero (addr 64) x y ∧ Seeking m s y changes516 64 := by
  have c : Shared m.image (seek m) := by
    left
    cases m with
    | keygen => exact TopSeek.keygen
    | sign => exact TopSeek.signer
  obtain ⟨_,_,_,_,z,v,heap,mem⟩ := a.live.installed r (by unfold changes64 changes128; decide)
  have step : word x (addr 64) 24 = 0 := by
    exact (live_word mem 64 24 (by decide) (by unfold untouched changes64 changes128; decide)).trans
      (congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).step)
  have j := a.join
  have start : word x (x.getReg .x4) 0 = 0x3c3030 := by
    rw [← first_eq]; exact j.update.start
  obtain ⟨y,run,pc,back⟩ := c.zero_draw j.pc j.mode j.parent step
    (by rw [j.frame]; unfold Span; decide) (by unfold Span; decide)
    (by rw [j.frame]; unfold Span; decide) (by rw [start]; unfold Span; decide)
  exact ⟨y,run,back,pc,back.frame,back.mode,by unfold changes516 changes64 changes128; decide,
    a.live.zero back (by constructor <;> decide)⟩

structure FifthSeek (m : Mode) (h : Hash) (s t u z : MachineState) : Prop
    extends Seeking m s z changes516 516 where
  step64 : word z (addr 64) 24 = 1
  cursor64 : word z (addr 64) 28 = 0
  step128 : word z (addr 128) 24 = 1
  cursor128 : word z (addr 128) 28 = 0x48f470
  start : word z (addr 128) 0 = 0x3c3030
  finish : (extractWord32 (z.getMem (addr 128)) 1).toNat = 0x3c3050
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  trace : ∃ w x y a b, Runs m h u x 72 219 1 ∧ Insert128 m h s t u w x ∧
    Steps m.image x 21 21 y ∧ AfterZero (addr 64) x y ∧ Seeking m s y changes516 64 ∧
    Steps m.image y 18 18 a ∧ Seeking m s a changes516 129 ∧
    Steps m.image a 18 18 b ∧ Seeking m s b changes516 258 ∧
    Steps m.image b 18 18 z ∧ Kept y z ∧
    JoinedRecord z 0x3c3030 0x48f450 0x48f7f8 (parentAnswer h w) 16

theorem SecondInsertion.fifth (b : SecondInsertion m h s v t u) (a : FourthSeek m h s v k)
    (r : Loaded m h seed ra sp s) :
    ∃ z, Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z := by
  obtain ⟨w,x,insert,j⟩ := b.insert128 a r
  obtain ⟨y,up,back,at64⟩ := j.ascend r
  obtain ⟨i,first,at129,ki⟩ := at64.down r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (side := 1) (by decide) back.step back.cursor
  obtain ⟨n,second,at258,kn⟩ := at129.left r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (by unfold untouched changes516 changes64 changes128; decide)
  obtain ⟨z,last,seek,kz⟩ := at258.left r
    (by unfold openRow untouched changes516 changes64 changes128; decide +kernel)
    (by unfold untouched changes516 changes64 changes128; decide)
  have kept := (ki.trans kn).trans kz
  have same (q : Word) : z.getMem q = y.getMem q := congrFun kept.mem q
  have read (q : Word) (ne : q ≠ addr 64 + 24) : z.getMem q = x.getMem q :=
    (same q).trans (back.keep q ne)
  have path := ((up.trans first).trans second).trans last
  refine ⟨z,LeafAll.join insert (LeafAll.steps path),seek,?_,?_,?_,?_,?_,?_,?_,
    w,x,y,i,n,insert,j,up,back,at64,first,at129,second,at258,last,kept,j.join.update.record.move ?_⟩
  · rw [word,same]; exact back.step
  · rw [word,same]; exact back.cursor
  · rw [word,read _ (by decide)]; exact j.join.step
  · rw [word,read _ (by decide)]; exact j.join.cursor
  · have start := j.join.update.start
    rw [TopHash.start,j.join.frame] at start
    rw [word,read _ (by decide)]; exact start
  · have finish := j.join.update.finish
    rw [TopHash.slot,j.join.frame,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)] at finish
    rw [read _ (by decide)]; exact finish
  · intro q bank
    exact (read q (by rintro rfl; exact absurd bank.1 (by decide))).trans (j.marks q bank)
  · intro q hq
    exact read q (by rintro rfl; exact absurd hq (by decide))
end
#print axioms Insert128.ascend
#print axioms SecondInsertion.fifth
end Alias29.U2752.HT3.Launch
