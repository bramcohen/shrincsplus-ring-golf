import HT3LaunchGroupSide2752

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {m : Mode} {h : Hash} {s t u v : MachineState}
  {seed : BitVec 128} {ra sp d l r : Word} {w ws other : List Word} {j p : Nat}

theorem Built.prepend (a : Built m s u v (other ++ w) ws j d)
    (prior : Preserves t u other l) (le : d.toNat ≤ l.toNat) :
    Built m s t v w (ws ++ other) j d := by
  refine ⟨a.pc,a.mode,a.frame,a.parent,a.start,a.finish,a.bounds,a.slot,?_,?_,
    prior.trans a.preserved le le_rfl⟩
  · rw [List.append_assoc]; exact a.live
  · rw [List.append_assoc]; exact a.link

theorem Built.returning (b : Built m s u v w ws (2*j+1) r) (pending : Waiting v j l 0)
    (z : TopSeek.label v r = 0) (lo : 2 ≤ j) : ReturningRight m v (addr j) l r := by
  have bound := b.bounds.2
  have hi : j < 412 := by omega
  have child := frame_bounds (j := 2*j+1) (by omega) bound
  have other := frame_bounds (j := 2*j) (by omega) (by omega)
  have up := frame_bounds (j := j) (by omega) (by omega)
  have sib : addr (2*j+1) ^^^ 64 = addr (2*j) := (siblings ⟨j,hi⟩).2
  refine ⟨b.pc,b.mode,?_,pending.step,?_,?_,z.trans pending.label.symm,?_,?_,
    ⟨up.1.align,up.1.hi⟩,⟨pending.slot.2.2,(slot_span pending.slot).hi⟩,
    ⟨b.slot.2.2,(slot_span b.slot).hi⟩⟩
  · rw [b.parent,show (2*j+1)/2 = j by omega]
  · rw [b.frame,sib]; exact pending.start
  · rw [b.frame]; exact b.start
  · rw [b.frame]; exact ⟨child.1.align,child.1.hi⟩
  · rw [b.frame,sib]; exact ⟨other.1.align,other.1.hi⟩

def parentWrites (j : Nat) := [addr j,addr j + 24]

theorem Built.join (b : Built m s u v w ws (2*j+1) r) (root : Loaded m h seed ra sp s)
    (pending : Waiting v j l 0) (z : TopSeek.label v r = 0) (ok : emptyAt (ws ++ w) j d p) :
    ∃ t x, Runs m h v x 72 219 1 ∧
      LazyJoin m h v t x (addr j) (addr (j/2)) d l r p ∧ Built m s v x (ws ++ w) (parentWrites j) j d := by
  have inputs := table b.live root b.link ok
  have left := slot_span pending.slot
  have right := slot_span b.slot
  obtain ⟨t,x,path,out⟩ := (b.returning pending z ok.1).insert inputs
    ⟨left.lo,le_trans (by omega) left.hi,left.align⟩
    ⟨right.lo,le_trans (by omega) right.hi,right.align⟩ h
  obtain ⟨lo,hi,_,_,_,_,_,_,slot⟩ := ok
  have low := slot.1
  have high := slot.2.1
  have endFrame := (frame_bounds (j := j) (by omega) hi).2
  have n : (24 : Word).toNat = 24 := rfl
  have plus : (addr j + 24).toNat = (addr j).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by omega),n]
  have ne (q : Word) (hq : 0xb2000 ≤ q.toNat) : q ≠ addr j ∧ q ≠ addr j + 24 := by
    constructor <;> intro e <;> rw [e] at hq <;> omega
  refine ⟨t,x,path,out,out.pc,out.mode,out.frame,out.parent,?_,out.update.finish,⟨lo,hi⟩,
    slot,b.live.join out low,?_,⟨?_,?_⟩⟩
  · have start := out.update.start
    rw [TopHash.start,out.frame] at start
    rw [← first_eq]; exact start
  · have sep := ne 0xb2000 (by decide)
    simp only [parentWrites,List.cons_append,List.nil_append,List.mem_cons,not_or]
    exact ⟨sep.1,sep.2,b.link⟩
  · intro q lq hq skip
    simp only [parentWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact out.keep q skip.1 skip.2 (.inr lq) (.inl hq)
  · intro q bank
    have lo := bank.1
    obtain ⟨a,c⟩ := ne q (by omega)
    exact out.keep q a c (.inr (by omega)) (.inr (by omega))
end
section
open ShrincsGolf RiscvZkvm.Rv64
variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp l r d : Word} {w : List Word} {j : Nat}

def rightWrites (w : List Word) (j : Nat) := across (addr (2*j) :: w) j

def pairWrites (j : Nat) :=
  (parentWrites j ++ [addr (2*j+1)]) ++ [addr j+24] ++ [addr (2*j)]

def pairOK (w : List Word) (j : Nat) (l r d : Word) : Prop :=
  tipAt w (2*j) l ∧ canCross (addr (2*j) :: w) j ∧ tipAt (rightWrites w j) (2*j+1) r ∧
  survives [addr (2*j+1)] j l r ∧ emptyAt (addr (2*j+1) :: rightWrites w j) j d 1 ∧
  d.toNat ≤ l.toNat ∧ d.toNat ≤ r.toNat

structure PairRun (m : Mode) (h : Hash) (s u v : MachineState) (w : List Word)
    (j : Nat) (l r d : Word) : Prop extends Built m s u v w (pairWrites j) j d where
  zero : TopSeek.label v d = 0
  trace : ∃ a x b t, Runs m h u a 72 219 1 ∧ Tip m h s u a w (2*j) l ∧
    Steps m.image a 39 39 x ∧ Crossed m s a x (addr (2*j) :: w) j l ∧
    Runs m h x b 72 219 1 ∧ Tip m h s x b (rightWrites w j) (2*j+1) r ∧
    Runs m h b v 72 219 1 ∧ LazyJoin m h b t v (addr j) (addr (j/2)) d l r 1

theorem run_pair (a : Seeking m s u w (2*j)) (root : Loaded m h seed ra sp s)
    (ok : pairOK w j l r d) :
    ∃ v, Runs m h u v 255 696 3 ∧ PairRun m h s u v w j l r d := by
  obtain ⟨left,cross,right,keep,table,le,re⟩ := ok
  obtain ⟨z,head,first⟩ := run_tip a root left
  obtain ⟨x,steps,across⟩ := first.cross root first.record.zero cross
  obtain ⟨b,tail,last⟩ := run_tip across.next root right
  have pending := across.pending.move last.preserved keep
  obtain ⟨t,v,run,joined,out⟩ := last.join root pending last.record.zero table
  have cap := cross.2.2.1
  have full := ((out.prepend last.preserved re).prepend
      (across.preserves cap d) le_rfl).prepend first.preserved le
  exact ⟨v,LeafAll.join (LeafAll.join (LeafAll.join head (LeafAll.steps steps)) tail) run,
    full,joined.update.record.zero,z,x,b,t,head,first,steps,across,tail,last,run,joined⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64
variable {m : Mode} {h : Hash} {s u v : MachineState}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {j p : Nat}

structure Addresses where
  first : Word
  second : Word
  third : Word
  fourth : Word
  left : Word
  right : Word
  parent : Word

def middle (w : List Word) (j : Nat) := across (pairWrites (2*j) ++ w) j

def groupWrites (j : Nat) :=
  (parentWrites j ++ pairWrites (2*j+1)) ++ [addr j+24] ++ pairWrites (2*j)

def groupOK (w : List Word) (j : Nat) (d : Addresses) (p : Nat) : Prop :=
  pairOK w (2*j) d.first d.second d.left ∧ canCross (pairWrites (2*j) ++ w) j ∧
  openRow (middle w j) (2*j+1) ∧ untouched (middle w j) (addr (2*j+1) + 24) ∧
  pairOK (middle w j) (2*j+1) d.third d.fourth d.right ∧
  survives (pairWrites (2*j+1)) j d.left d.right ∧
  emptyAt (pairWrites (2*j+1) ++ middle w j) j d.parent p ∧
  d.parent.toNat ≤ d.left.toNat ∧ d.parent.toNat ≤ d.right.toNat

structure FourRun (m : Mode) (h : Hash) (s u v : MachineState) (w : List Word)
    (j : Nat) (d : Addresses) (p : Nat) : Prop
    extends Built m s u v w (groupWrites j) j d.parent where
  trace : ∃ a x y b t, Runs m h u a 255 696 3 ∧
    PairRun m h s u a w (2*j) d.first d.second d.left ∧
    Steps m.image a 39 39 x ∧ Crossed m s a x (pairWrites (2*j) ++ w) j d.left ∧
    Steps m.image x 18 18 y ∧ Kept x y ∧ Seeking m s y (middle w j) (2*(2*j+1)) ∧
    Runs m h y b 255 696 3 ∧ PairRun m h s y b (middle w j) (2*j+1) d.third d.fourth d.right ∧
    Runs m h b v 72 219 1 ∧ LazyJoin m h b t v (addr j) (addr (j/2)) d.parent d.left d.right p

theorem run_four {d : Addresses} (a : Seeking m s u w (2*(2*j))) (root : Loaded m h seed ra sp s)
    (ok : groupOK w j d p) : ∃ v, Runs m h u v 639 1668 7 ∧ FourRun m h s u v w j d p := by
  obtain ⟨left,cross,row,cur,right,keep,table,le,re⟩ := ok
  obtain ⟨z,head,first⟩ := run_pair a root left
  obtain ⟨x,steps,both⟩ := first.cross root first.zero cross
  obtain ⟨y,down,next,kept⟩ := both.next.left root row cur
  obtain ⟨b,tail,last⟩ := run_pair next root right
  have pending := (both.pending.descend kept).move last.preserved keep
  obtain ⟨t,v,run,joined,out⟩ := last.join root pending last.zero table
  have bridge : Preserves z y [addr j+24] d.parent := by
    have q := both.preserves cross.2.2.1 d.parent
    exact ⟨fun i lo hi ne => (congrFun kept.mem i).trans (q.keep i lo hi ne),
      fun i hi => (congrFun kept.mem i).trans (q.marks i hi)⟩
  have full := ((out.prepend last.preserved re).prepend bridge le_rfl).prepend first.preserved le
  have front := LeafAll.join head (LeafAll.steps (steps.trans down))
  exact ⟨v,LeafAll.join (LeafAll.join front tail) run,full,
    z,x,y,b,t,head,first,steps,both,down,kept,next,tail,last,run,joined⟩
end
#print axioms run_four
end Alias29.U2752.HT3.Launch.Group
