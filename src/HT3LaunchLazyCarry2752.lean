import HT3LaunchLazyDemand2752

/-! Update the global list lengths and preserve the state and record
areas of every other frame, even when a twin flag is set. -/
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

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw} {c : Nat → Nat}
  {j k i steps blocks : Nat} {w : List Word} {q : Word}

def bump (c : Nat → Nat) (j blocks : Nat) (i : Nat) :=
  c i + if i = j then blocks else 0

theorem bump.grows (c : Nat → Nat) (j b : Nat) (i : Nat) : c i ≤ bump c j b i :=
  Nat.le_add_right _ _

theorem bump.zero (c : Nat → Nat) (j : Nat) : bump c j 0 = c := by
  funext i
  simp [bump]

abbrev Round (m : Mode) (h : Hash) (s u z : MachineState) (c : Nat → Nat) (a : Draw)
    (k steps blocks : Nat) :=
  Transition m h s u z a mutableWords k (c a.j) (Frames.modulus (a.j/2)) steps blocks

theorem fold_live (b : LiveHeap s u (q :: w)) (mem : q ∈ w) : LiveHeap s u w := by
  refine ⟨b.tree,b.regs,?_⟩
  intro p low high keep
  apply b.keep p low high
  simp only [List.mem_cons,not_or]
  exact ⟨by rintro rfl; exact keep mem,keep⟩

theorem Round.inventory (b : Round m h s u z c a k steps blocks) (d : Demand u c a)
    (inv : Inventory s u c) (room : c a.j < capacity a.j) :
    Inventory s z (bump c a.j blocks) := by
  have hi := d.hi
  have small : a.j < 824 := by omega
  have atNode := Frames.addr_nat (j := a.j) (by omega)
  have state := (d.layout inv).state
  obtain ⟨word0,word24⟩ := mutable_at small
  rcases b.result with ⟨rfl,_,miss,next⟩ | ⟨rfl,_,_,_,_,_,out⟩
  · rw [bump.zero]
    refine ⟨fold_live next.live word24,?_⟩
    intro i lo hi
    have pos := Frames.addr_nat (j := i) (by omega)
    apply (inv.lists i lo hi).move
    exact miss.keep _ (by intro e; have := congrArg BitVec.toNat e; omega)
  refine ⟨fold_live (fold_live out.live (.tail _ word0)) word24,?_⟩
  intro i lo hi
  by_cases eq : i = a.j
  · subst i
    have node := inv.lists a.j d.lo small
    refine ⟨out.start.trans node.start,?_,by simp [bump]; omega⟩
    rw [out.finish,node.finish]
    rw [bump,if_pos rfl]
    omega
  have pos := Frames.addr_nat (j := i) (by omega)
  have low := (inv.output d.lo d.hi room).low
  rw [bump,if_neg eq,Nat.add_zero]
  apply (inv.lists i lo hi).move
  exact out.keep _ (by intro e; have := congrArg BitVec.toNat e; omega)
    (by intro e; have := congrArg BitVec.toNat e; omega) (.inr (by omega)) (.inl (by omega))

/-- A saved row's STEP/CUR word and entire record area. -/
def Protected (j : Nat) (q : Word) :=
  q = addr j+24 ∨ (base j ≤ q.toNat ∧ q.toNat < base j+32*capacity j)

theorem Round.keep (b : Round m h s u z c a k steps blocks) (d : Demand u c a)
    (inv : Inventory s u c) (room : c a.j < capacity a.j) (hi : j < 824) (ne : j ≠ a.j)
    (safe : Protected j q) : z.getMem q = u.getMem q := by
  have top := d.hi
  have pos := Frames.addr_nat (j := a.j) (by omega)
  have state := (d.layout inv).state
  have loc := Frames.addr_nat (j := j) (by omega)
  have low := (pool hi).1
  have n24 : (24 : Word).toNat = 24 := rfl
  have next : (addr j+24).toNat = 0x92000+64*j+24 := by
    rw [BitVec.toNat_add_of_lt (by omega),loc,n24]
  have sep : q ≠ addr a.j ∧ q ≠ addr a.j+24 ∧ 0x2060 ≤ q.toNat := by
    have p : q.toNat = 0x92000+64*j+24 ∨ base j ≤ q.toNat := by
      rcases safe with rfl|⟨hb,_⟩
      · exact .inl next
      · exact .inr hb
    exact ⟨by intro e; have := congrArg BitVec.toNat e; omega,
      by intro e; have := congrArg BitVec.toNat e; omega,by omega⟩
  rcases b.result with ⟨_,_,miss,_⟩ | ⟨_,_,_,_,_,_,out⟩
  · exact miss.keep q sep.2.1
  apply out.keep _ sep.1 sep.2.1 (.inr sep.2.2)
  have head := inv.lists a.j d.lo (by omega)
  have count := head.finish
  have baseLow := (pool (j := a.j) (by omega)).1
  have start : (word u (addr a.j) 0).toNat = base a.j := by
    rw [head.start,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (pool (j := a.j) (by omega)).2; omega)]
  rcases safe with rfl|⟨lb,hb⟩
  · exact .inl (by omega)
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := separate lt
    exact .inl (by omega)
  · have := separate gt
    exact .inr (by omega)

#print axioms bump.grows
#print axioms bump.zero
#print axioms fold_live
#print axioms Round.inventory
#print axioms Round.keep
end Alias29.U2752.HT3.Launch.Group.Lazy
