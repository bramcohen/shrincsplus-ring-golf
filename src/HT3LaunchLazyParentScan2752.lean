import HT3LaunchLazyDescent2752

/-! Handle an arbitrary partner scan after a child return or a saved
cursor. A miss leaves a new clear request and retains both subtrees. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k n b x y p q : Nat}

/-- An exhausted scan paid from the pending row's allowance. -/
structure Skipped (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (j n b q : Nat) : Prop extends Path m h s u z c d j n b where
  same : d j = c j
  cost : bill c j + n + q ≤ bill d j + resumeCost j
  children : Children z d j

theorem Skipped.continueWith (f : Skipped m h s u t c d j n b q)
    (tail : Outcome m h s t z d e j x y p (resumeCost j)) :
    Outcome m h s u z c e j (n+x) (b+y) p q := by
  have front := f.cost
  have back := tail.cost
  exact ⟨f.toPath.trans tail.toPath,by rw [tail.length,f.same],by omega,tail.result⟩

theorem Pending.scan (f : Pending m h s u t c d a n b k q)
    (hi : a.j < 206) (room : c a.j < capacity a.j) (r : Loaded m h seed ra sp s) :
    (∃ z x, Outcome m h s u z c (bump d a.j 1) a.j (n+x) (b+1) 1 q) ∨
    ∃ z x, Skipped m h s u z c d a.j (n+x) b q ∧ Asking m z d a.otherSide := by
  have p := f.ready
  have lo := p.lo
  have top := p.hi
  have inv := (f.root lo).inventory
  have ready : d a.j < capacity a.j := by rw [f.same]; exact room
  obtain ⟨z,x,y,out⟩ := (p.entry inv r ready).run (p.layout inv) r inv.live saved_link
    (inv.output lo top ready)
  have scan : Round m h s t z d a k x y := out
  have path : Path m h s t z d (bump d a.j y) a.j x y :=
    ⟨fun i lt apart => scan.work p.toDemand inv ready lt (by rintro rfl; exact apart .here),
      volume_inc _ lo top y⟩
  have whole := f.toPath.trans path
  have sides := f.children.move (show 0 < a.j by omega)
    (fun i gt lt => scan.work p.toDemand inv ready lt (ne_of_gt gt))
  have cost := f.budget
  have upper := out.bound.2
  rcases scan.result with ⟨rfl,price,miss,_⟩ | ⟨rfl,_⟩
  · rw [bump.zero,Nat.add_zero] at whole
    rw [bump.zero] at sides
    exact .inr ⟨z,x,⟨whole,f.same,by omega,sides⟩,f.counts.turn p.toDemand ready miss⟩
  obtain ⟨i,_,_,_,_,park,_⟩ := scan.suspend p.toDemand inv ready
  have saved : Parked m s z (bump d a.j 1) (a.next i) :=
    ⟨park,f.counts.next lo i,Nat.zero_lt_succ _⟩
  refine .inl ⟨z,x,whole,by rw [bump,if_pos rfl,f.same],?_,
    .inr ⟨rfl,sides.join saved.rest,a.next i,rfl,saved⟩⟩
  have billNext : bill (bump d a.j 1) a.j = bill d a.j + rate a.j := by
    simpa only [bill,Nat.mul_one] using volume_bump rate d lo top 1
  rw [billNext,rate,if_pos hi,insertCost]
  simp at upper ⊢
  omega

#print axioms Skipped.continueWith
#print axioms Pending.scan
end Alias29.U2752.HT3.Launch.Group.Lazy
