import HT3LaunchLazyCarry2752

/-! A successful insertion suspends a shorter row. Verified work on
other frames can be composed before returning with the saved cursor. -/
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
variable {m : Mode} {h : Hash} {s u t v z : MachineState} {c e f : Nat → Nat} {a : Draw}
  {j k i steps blocks x y : Nat}

/-- A checked intervening execution. It may append at other frames.
The suspended frame retains its list, STEP and CUR. -/
structure Work (m : Mode) (h : Hash) (s u z : MachineState) (c e : Nat → Nat)
    (j steps blocks : Nat) : Prop where
  run : Runs m h u z steps (steps+147*blocks) blocks
  marks : ∀ q, Retained.Bank q → z.getMem q = u.getMem q
  inventory : Inventory s z e
  grows : ∀ i, c i ≤ e i
  length : e j = c j
  keep : ∀ q, Protected j q → z.getMem q = u.getMem q

theorem Work.trans (b : Work m h s u t c e j steps blocks) (d : Work m h s t z e f j x y) :
    Work m h s u z c f j (steps+x) (blocks+y) :=
  ⟨LeafAll.price_eq (LeafAll.join b.run d.run) rfl (by omega) rfl,
    fun q hq => (d.marks q hq).trans (b.marks q hq),d.inventory,
    fun i => (b.grows i).trans (d.grows i),d.length.trans b.length,
    fun q hq => (d.keep q hq).trans (b.keep q hq)⟩

theorem Work.ordinary (inv : Inventory s u c) (run : Steps m.image u steps steps z)
    (kept : Kept u z) : Work m h s u z c c j steps 0 :=
  ⟨LeafAll.steps run,fun q _ => congrFun kept.mem q,
    ⟨inv.live.descend kept,fun i lo hi => (inv.lists i lo hi).move (congrFun kept.mem _)⟩,
    fun _ => le_rfl,rfl,fun q _ => congrFun kept.mem q⟩

theorem Round.work (b : Round m h s u z c a k steps blocks) (d : Demand u c a)
    (inv : Inventory s u c) (room : c a.j < capacity a.j) (hi : j < 824) (ne : j ≠ a.j) :
    Work m h s u z c (bump c a.j blocks) j steps blocks :=
  ⟨b.run,b.marks,b.inventory d inv room,bump.grows _ _ _,by rw [bump,if_neg ne,Nat.add_zero],
    fun _ => b.keep d inv room hi ne⟩

structure Suspended (m : Mode) (s z : MachineState) (c : Nat → Nat) (a : Draw) : Prop
    extends Demand z c a where
  pc : z.pc = loc (seek m) 18
  frame : z.getReg .x4 = addr a.j
  cursor : word z (addr a.j) 28 = a.cursor
  inv : Inventory s z c

theorem Round.suspend (b : Round m h s u z c a k steps 1) (d : Demand u c a)
    (inv : Inventory s u c) (room : c a.j < capacity a.j) :
    ∃ i, i < a.remaining ∧ a.missed u i ∧ a.equal u i ∧
      (a.next i).remaining+i+1 = a.remaining ∧
      Suspended m s z (bump c a.j 1) (a.next i) ∧
      steps ≤ k+4*i+9+48+7*c a.j := by
  obtain ⟨_,i,t,v,price,_,out⟩ := b.result.resolve_left (fun miss => by have := miss.1; omega)
  obtain ⟨cur,seen,len⟩ := out.choice.next (d.layout inv)
  have scan := TopTwins.scanCost_bound v 0 (c a.j)
  unfold scanSteps at price
  refine ⟨i,out.choice.lt,out.choice.skipped,out.choice.hit,len,?_,by omega⟩
  exact ⟨⟨d.lo,d.hi,out.append.mode,out.step,seen,
    lt_of_lt_of_le d.draw (bump.grows _ _ _ _),d.partners.trans (bump.grows _ _ _ _),
    d.atDraw,d.atStart⟩,out.append.pc,out.frame,out.cur.trans cur.symm,b.inventory d inv room⟩

theorem Suspended.reenter (p : Suspended m s u c a) (b : Work m h s u z c e a.j steps blocks)
    (pc : z.pc = seek m) (frame : z.getReg .x4 = addr a.j) (mode : z.getReg .x7 = 0) :
    Arrival m z e a 25 := by
  have saved := b.keep _ (.inl rfl)
  refine ⟨⟨p.lo,p.hi,mode,?_,p.seen,lt_of_lt_of_le p.draw (b.grows _),
    p.partners.trans (b.grows _),p.atDraw,p.atStart⟩,.inr ⟨rfl,pc,frame,?_⟩⟩
  · rw [word,show alignToDword 24#64 = 24 by rfl,saved]; exact p.step
  · rw [word,show alignToDword 28#64 = 24 by rfl,saved]; exact p.cursor

#print axioms Work.trans
#print axioms Work.ordinary
#print axioms Round.work
#print axioms Round.suspend
#print axioms Suspended.reenter
end Alias29.U2752.HT3.Launch.Group.Lazy
