import HT3LaunchLazyRequest2752

/-! Accumulate the exact machine trace across repeated bottom
requests. Separate local work from intervening caller work. -/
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
variable {start : MachineState} {hits : Nat} {halted : Bool}

/-- n counts local instructions. x and y count caller instructions
and caller HASH blocks. Only the final blocked request incurs the
additional 68-instruction allowance. -/
structure Tally (m : Mode) (h : Hash) (s start u : MachineState) (c d : Nat → Nat)
    (j n draws pairs x y : Nat) (halted : Bool) : Prop where
  lo : 206 ≤ j
  hi : j < 412
  run : Runs m h start u (n+x) (n+x+147*(draws+pairs+y)) (draws+pairs+y)
  marks : ∀ q, Retained.Bank q → u.getMem q = start.getMem q
  inventory : Inventory s u d
  fuel : vacancies d j + draws = vacancies c j
  length : d j = c j + pairs
  price : n ≤ 160*draws + 185*pairs + (if halted then 68 else 0)
  stop : halted = true → Blocked m u d j

theorem Tally.begin (inv : Inventory s u c) (lo : 206 ≤ j) (hi : j < 412) (h : Hash) (m : Mode) :
    Tally m h s u u c c j 0 0 0 0 0 false :=
  ⟨lo,hi,LeafAll.steps (.refl _),fun _ _ => rfl,inv,rfl,rfl,by decide,by simp⟩

theorem Tally.add (p : Tally m h s start u c d j n draws pairs x y false)
    (b : Service m h s u z d e j i k hits) :
    Tally m h s start z c e j (n+i) (draws+k) (pairs+hits) x y (hits == 0) := by
  obtain ⟨run,inv,marks,_⟩ := b.bound
  have used := p.fuel
  have more := b.fuel
  have previous := p.length
  have current := b.length
  have price := b.price
  have paid := p.price
  refine ⟨p.lo,p.hi,LeafAll.price_eq (LeafAll.join p.run run) (by omega) (by omega) (by omega),
    fun q hq => (marks q hq).trans (p.marks q hq),inv,by omega,by omega,?_,?_⟩
  · rcases b.result with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at paid ⊢ <;> omega
  · rcases b.result with ⟨rfl,stop⟩|⟨rfl,_⟩
    · exact fun _ => stop
    simp

theorem Tally.caller (p : Tally m h s start u c d j n draws pairs x y false)
    (b : Aside m h s u z d e j i k) :
    Tally m h s start z c e j n draws pairs (x+i) (y+k) false := by
  refine ⟨p.lo,p.hi,LeafAll.price_eq (LeafAll.join p.run b.run) (by omega) (by omega) (by omega),
    fun q hq => (b.marks q hq).trans (p.marks q hq),b.inventory,?_,
    b.length.trans p.length,p.price,by simp⟩
  rw [vacancies,b.left,b.right]
  exact p.fuel

theorem Tally.bound (p : Tally m h s start u c d j n draws pairs x y halted) :
    draws ≤ vacancies c j ∧ pairs ≤ capacity j - c j ∧
    n + 147*(draws+pairs) ≤ 307*vacancies c j + 332*(capacity j - c j) + 68 ∧
    draws+pairs ≤ 24 ∧ n ≤ 4258 ∧ n+147*(draws+pairs) ≤ 7786 := by
  have lo := p.lo
  have hi := p.hi
  have cap := bottom_cap lo hi
  have used := (p.inventory.lists j (by omega) (by omega)).bound
  have total : vacancies c j ≤ 10 := Nat.sub_le _ _
  have fuel := p.fuel
  have len := p.length
  have price := p.price
  split at price <;> omega

#print axioms Tally.begin
#print axioms Tally.add
#print axioms Tally.caller
#print axioms Tally.bound
end Alias29.U2752.HT3.Launch.Group.Lazy
