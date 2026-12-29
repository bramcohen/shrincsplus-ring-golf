import HT3LaunchLazyRepeat2752

/-! The first loaded pair leaves a saved cursor at the end of its
row. On reentry the empty suffix advances to STEP 2 in 30 instructions. -/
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
  {a : Draw} {c d e : Nat → Nat} {i j k x y n draws pairs : Nat}

theorem Parked.empty (p : Parked m s u c a) (endRow : a.remaining = 0)
    (room : c a.j < capacity a.j) (w : Aside m h s u t c d a.j x y)
    (pc : t.pc = seek m) (frame : t.getReg .x4 = addr a.j) (mode : t.getReg .x7 = 0)
    (r : Loaded m h seed ra sp s) :
    ∃ z, Round m h s t z d a 25 30 0 ∧ Asking m z d a.otherSide ∧ Inventory s z d := by
  obtain ⟨entry,counts,_⟩ := p.resume w pc frame mode
  have free : d a.j < capacity a.j := by rw [w.length]; exact room
  have inv := w.inventory
  obtain ⟨z,n,b,out⟩ := (entry.entry inv r free).run (entry.layout inv) r inv.live saved_link
    (inv.output p.lo p.hi free)
  have scan : Round m h s t z d a 25 n b := out
  obtain ⟨rfl,price,miss,_⟩ := scan.result.resolve_right (by
    rintro ⟨_,i,_,_,_,_,hit⟩
    have lt := hit.choice.lt
    omega)
  rw [endRow] at price
  subst n
  have heap := scan.inventory entry.toDemand inv free
  rw [bump.zero] at heap
  exact ⟨z,scan,counts.turn entry.toDemand free miss,heap⟩

def firstCounts := post initialCount firstDraw 1

theorem first_service (r : Loaded m h seed ra sp s) :
    ∃ t, Service m h s s t initialCount firstCounts 256 162 1 1 ∧
      Parked m s t firstCounts (firstDraw.next 0) := by
  obtain ⟨_,t,visit,b,_⟩ := first_join r
  have ask := first_ask r
  obtain ⟨i,lt,park⟩ := visit.park ask
  have hi : i < 1 := lt
  have zero : i = 0 := by omega
  subst i
  have pre (j : Nat) (_ : Away firstDraw.j j) : Work m h s s s initialCount initialCount j 0 0 :=
    Work.ordinary (initial r) (.refl _) ⟨fun _ _ => rfl,rfl⟩
  exact ⟨t,b.extend (by decide) ask.hi (visit.exit ask) pre (by decide) (.inl rfl),park⟩

theorem first_again (r : Loaded m h seed ra sp s) :
    ∃ t, Service m h s s t initialCount firstCounts 256 162 1 1 ∧
    ∀ {u d x y}, Aside m h s t u firstCounts d 256 x y →
      u.pc = seek m → u.getReg .x4 = addr 256 → u.getReg .x7 = 0 →
      ∃ z, Round m h s u z d (firstDraw.next 0) 25 30 0 ∧
        Asking m z d (request 256 1 false 0) ∧ Inventory s z d ∧
        Runs m h s z (192+x) (486+x+147*y) (2+y) ∧
        ∀ q, Retained.Bank q → z.getMem q = s.getMem q := by
  obtain ⟨t,service,park⟩ := first_service r
  refine ⟨t,service,?_⟩
  intro u d x y work pc frame mode
  obtain ⟨z,scan,ask,inv⟩ := park.empty (by decide) (by decide) work pc frame mode r
  obtain ⟨run,_,marks,_⟩ := service.bound
  exact ⟨z,scan,ask,inv,LeafAll.price_eq (LeafAll.join (LeafAll.join run work.run) scan.run)
    (by omega) (by omega) (by omega),
    fun q hq => (scan.marks q hq).trans ((work.marks q hq).trans (marks q hq))⟩

#print axioms Parked.empty
#print axioms first_service
#print axioms first_again
end Alias29.U2752.HT3.Launch.Group.Lazy
