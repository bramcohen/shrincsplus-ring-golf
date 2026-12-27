import HT3LaunchLazyAllowance2752

/-! A complete subtree call returns one pair or stops at a full
descendant. All outside frames retain their records and cursors. -/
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

/-- A segment writes only inside j's subtree. Each HASH contributes
exactly one new slot somewhere in that subtree. -/
structure Path (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (j n b : Nat) : Prop where
  work : ∀ i, i < 824 → ¬ Under j i → Work m h s u z c d i n b
  added : volume d j = volume c j + b

theorem Path.trans (f : Path m h s u t c d j n b) (g : Path m h s t z d e j x y) :
    Path m h s u z c e j (n+x) (b+y) :=
  ⟨fun i hi away => (f.work i hi away).trans (g.work i hi away),
    by rw [g.added,f.added,Nat.add_assoc]⟩

theorem Path.root (f : Path m h s u t c d j n b) (lo : 2 ≤ j) :
    Work m h s u t c d 1 n b :=
  f.work 1 (by decide) (by intro sub; have := sub.le; omega)

theorem Path.ordinary (inv : Inventory s u c) (run : Steps m.image u n n z)
    (keep : Kept u z) : Path m h s u z c c j n 0 :=
  ⟨fun _ _ _ => Work.ordinary inv run keep,rfl⟩

def Halt (m : Mode) (z : MachineState) (d : Nat → Nat) (j : Nat) :=
  ∃ i, Under j i ∧ i < 824 ∧ d i = capacity i ∧
    z.pc = loc (seek m) 159 ∧ z.getReg .x4 = addr i

def Sent (m : Mode) (s z : MachineState) (d : Nat → Nat) (j : Nat) :=
  Forest z d j ∧ ∃ row, row.j = j ∧ Parked m s z d row

/-- b counts all HASH calls. p counts only additions at j, hence
either zero or one. q reserves instructions for a saved suffix. -/
structure Outcome (m : Mode) (h : Hash) (s u z : MachineState) (c d : Nat → Nat)
    (j n b p q : Nat) : Prop extends Path m h s u z c d j n b where
  length : d j = c j+p
  cost : bill c j + n + q + (if p = 1 then returnCost j else 0) ≤
    bill d j + (if p = 0 then stopCost j else 0)
  result : (p = 0 ∧ Halt m z d j) ∨ (p = 1 ∧ Sent m s z d j)

def Solver (m : Mode) (h : Hash) (s : MachineState) (j : Nat) : Prop :=
  ∀ {u c}, AtSeek m u j → Inventory s u c → Forest u c j →
    ∃ z d n b p, Outcome m h s u z c d j n b p 0

theorem Outcome.bound (f : Outcome m h s u z c d j n b p q) (lo : 2 ≤ j) (hi : j < 412) :
    Runs m h u z n (n+147*b) b ∧ Inventory s z d ∧
    (∀ r, Retained.Bank r → z.getMem r = u.getMem r) ∧
    volume c j + b ≤ volume capacity j ∧ bill c j + n ≤ bill capacity j + stopCost j := by
  have w := f.root lo
  have mass := w.inventory.volume_le lo (by omega)
  have price := w.inventory.bill_le lo (by omega)
  have cost := f.cost
  exact ⟨w.run,w.inventory,w.marks,f.added ▸ mass,by split_ifs at cost <;> omega⟩

#print axioms Path.trans
#print axioms Path.root
#print axioms Path.ordinary
#print axioms Outcome.bound
end Alias29.U2752.HT3.Launch.Group.Lazy
