import HT3LaunchLazyPool2752

/-! One dynamic length for each nonroot frame, with START and END
in the actual machine memory. Keep the static row fields installed. -/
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
variable {m : Mode} {h : Hash} {s u v : MachineState} {seed : BitVec 128} {ra sp q : Word}
  {j n : Nat} {c : Nat → Nat}

/-- The doublewords containing START/END and STEP/CUR. Repeated
visits can change these fields without expanding the write list. -/
def mutableWords : List Word := (List.range 824).flatMap fun j => [addr j,addr j+24]

theorem mutable_at (hi : j < 824) :
    addr j ∈ mutableWords ∧ addr j+24 ∈ mutableWords := by
  constructor <;> apply List.mem_flatMap.mpr <;>
    exact ⟨j,List.mem_range.mpr hi,by simp⟩

theorem mutable_pos (hq : q ∈ mutableWords) :
    ∃ i < 824, q.toNat = 0x92000+64*i ∨ q.toNat = 0x92000+64*i+24 := by
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  have lt := List.mem_range.mp hi
  have pos := Frames.addr_nat (j := i) (by omega)
  refine ⟨i,lt,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl pos
  · have n24 : (24 : Word).toNat = 24 := rfl
    right
    rw [BitVec.toNat_add_of_lt (by omega),pos,n24]

theorem saved_link : 0xb2000 ∉ mutableWords := by
  intro hx
  obtain ⟨i,hi,eq⟩ := mutable_pos hx
  have num : (0xb2000 : Word).toNat = 0xb2000 := rfl
  omega

theorem header_live {d : Word} (lo : 1 ≤ j) (hi : j < 824)
    (off : d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 40) : untouched mutableWords (addr j+d) := by
  have pos := Frames.addr_nat (j := j) (by omega)
  have small : d.toNat = 8 ∨ d.toNat = 16 ∨ d.toNat = 32 ∨ d.toNat = 40 := by
    rcases off with rfl|rfl|rfl|rfl <;> decide
  have eq : (addr j+d).toNat = 0x92000+64*j+d.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega),pos]
  refine ⟨by omega,by omega,?_⟩
  intro hx
  have mem : addr j+d ∈ mutableWords := by
    simp only [List.mem_cons] at hx
    rcases hx with e|e|e
    · rw [e]; exact (mutable_at (by decide : 512 < 824)).1
    · rw [e]; exact (mutable_at (by decide : 256 < 824)).2
    · exact e
  obtain ⟨i,_,loc⟩ := mutable_pos mem
  omega

structure ListAt (u : MachineState) (j n : Nat) : Prop where
  start : word u (addr j) 0 = Frames.w (base j)
  finish : (word u (addr j) 4).toNat = base j + 32*n
  bound : n ≤ capacity j

structure Inventory (s u : MachineState) (c : Nat → Nat) : Prop where
  live : LiveHeap s u mutableWords
  lists : ∀ j, 2 ≤ j → j < 824 → ListAt u j (c j)

theorem ListAt.move (l : ListAt u j n) (same : v.getMem (addr j) = u.getMem (addr j)) :
    ListAt v j n := by
  refine ⟨?_,?_,l.bound⟩
  · rw [← first_eq,first,same]; exact (first_eq _ _).trans l.start
  · change ((extractWord32 (v.getMem (addr j + 0#64)) 1).zeroExtend 64).toNat = _
    rw [BitVec.add_zero,same,← BitVec.add_zero (addr j)]
    exact l.finish

def initialCount (j : Nat) := if j = 512 then 1 else 0

/-- At the first seek of frame 256 only tip 512 has a record.
The memory before further execution is the reference for LiveHeap. -/
theorem initial (r : Loaded m h seed ra sp s) : Inventory s s initialCount := by
  have live (w : List Word) : LiveHeap s s w := ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  refine ⟨live _,?_⟩
  intro i lo hi
  by_cases eq : i = 512
  · subst i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,par⟩ := r.trace
    have num : base 512 = 0x4bbb50 := by decide +kernel
    refine ⟨by rw [par.start,num]; rfl,?_,by decide⟩
    change ((extractWord32 (s.getMem (addr 512 + 0#64)) 1).zeroExtend 64).toNat = _
    rw [BitVec.add_zero,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),par.finish,num]
    rfl
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := (live []).installed r (by decide)
  have pos := Frames.addr_nat (j := i) (by omega)
  have safe : untouched [] (addr i+0#64) := by
    rw [BitVec.add_zero]
    have l : (addr 512).toNat = 0x9a000 := rfl
    have b : (addr 256+24).toNat = 0x96018 := rfl
    refine ⟨by omega,by omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨by intro e; have := congrArg BitVec.toNat e; omega,
      by intro e; have := congrArg BitVec.toNat e; omega⟩
  have fields := heap.readback i (by omega) hi
  have al := (frame_bounds (j := i) (by omega) hi).1.align
  rw [initialCount,if_neg eq]
  refine ⟨(live_word mem i 0 al safe).trans
    ((congrArg (BitVec.zeroExtend 64) fields.start).trans (list_start hi)),?_,Nat.zero_le _⟩
  have last := (live_word mem i 4 al safe).trans
    ((congrArg (BitVec.zeroExtend 64) fields.finish).trans (list_start hi))
  rw [last,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (pool hi).2; omega),Nat.mul_zero,Nat.add_zero]

#print axioms mutable_at
#print axioms mutable_pos
#print axioms saved_link
#print axioms header_live
#print axioms ListAt.move
#print axioms initial
end Alias29.U2752.HT3.Launch.Group.Lazy
