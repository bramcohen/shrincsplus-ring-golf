import RingLookupExit

/-! Reference code only. After saving the registers, deliberately clear
the return address and scan counter. Test a late match, a nonempty table
with no match, and the empty table. Stop at the first caller destination. -/

namespace Alias29.Images.Ring.Exit.Lookup.Example
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv AttemptFrame
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

def image : Image :=
  ⟨saveWords ++ [0x00000093, 0x00000913] ++ scanWords ++ restoreWords ++
    List.replicate 199 0 ++ [0x06080c63, 0x100000ef], []⟩

def initial (n : Nat) (y : Word) : MachineState :=
  { initialMachine with
    regs := fun r => match r with
      | .x1 => 5060
      | .x2 => sp
      | .x10 => 8192
      | .x11 => BitVec.ofNat 64 n
      | .x16 => 9
      | .x18 => 123
      | _ => 0
    mem := fun z =>
      if z = 8192 then 4 else if z = 8200 then 18 else
      if z = 8208 then 7 else if z = 8216 then y else 8 }

private theorem save : CodeAt image 4096 saveWords :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem clear : CodeAt image 4156 [0x00000093, 0x00000913] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem lookup : CodeAt image 4164 (scanWords ++ restoreWords) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem caller : Dispatch image 256 :=
  ⟨0x100000ef, CodeAt.of_take (by decide) (by decide) (by decide) rfl, rfl⟩

private theorem table {v a : MachineState} (pushed : Pushed image v a)
    {p : Nat} {xs : List (Word × Word)} (room : p + 16*xs.length ≤ (base sp).toNat)
    (h : Rows id v.mem p xs) : Rows id a.mem p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨l, r, t⟩ := h
    refine ⟨(pushed.frame _ (.inl ?_)).trans l, (pushed.frame _ (.inl ?_)).trans r,
      ih (by omega) t⟩ <;> rw [BitVec.toNat_ofNat] <;> omega

def Reaches (xs : List (Word × Word)) (y : Word) (cycles : Nat) (pc : Word) : Prop :=
  ∃ z, Steps image (initial xs.length y) cycles cycles z ∧ z.pc = pc ∧
    z.getReg .x2 = sp ∧ z.getReg .x18 = 123

theorem run (xs : List (Word × Word)) (y : Word) (len : xs.length ≤ 3)
    (data : Rows id (initial xs.length y).mem 8192 xs) :
    Reaches xs y (34 + cost id xs + charge (answer id xs))
      (if (answer id xs).isSome then 5320 else 5180) := by
  let v := initial xs.length y
  have entry : Entry v v := ⟨rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨a, pushed⟩ := push (v := v) save rfl
  let b := execInstrBr a (.ADDI .x1 .x0 0)
  let w := execInstrBr b (.ADDI .x18 .x0 0)
  have pc : a.pc = 4156 := pushed.pc
  have next : b.pc = 4160 := by change a.pc+4 = _; rw [pc]; rfl
  have run : Steps image a 2 2 w :=
    .step ((clear.fetch a pc).trans rfl) rfl
      (.step ((clear.tail.fetch b next).trans rfl) rfl (.refl _))
  have ready : Ready image a id 8192 w xs := by
    refine ⟨fun _ _ => rfl, pushed.ptr, ⟨pushed.keep .x10 (by decide),
      pushed.keep .x11 (by decide), by decide, ?_, table pushed ?_ data⟩, ?_⟩
    · unfold MEMORY_BYTES; omega
    · rw [show (base sp).toNat = 0xff6000 - 112 from rfl]; omega
    · rw [show w.pc = 4164 by change b.pc+4 = _; rw [next]; rfl]
      exact lookup
  obtain ⟨t, done⟩ := pushed.finish entry caller ready
  obtain ⟨z, branch, _, keep, dst⟩ := done.branch
  have path := ((pushed.steps.trans run).trans done.steps).trans branch
  refine ⟨z, path.of_eq (by omega) (by omega), ?_, keep.ptr, keep.preserved .x18 (by decide)⟩
  cases ans : answer id xs with
  | none => rw [ans] at dst; exact dst
  | some x => rw [ans] at dst; exact dst.1

/-- Two matches, at the second and third rows. The first one wins. -/
theorem late :
    Reaches [(4,18),(7,7),(8,8)] 7 48 5320 :=
  run _ _ (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem exhausted :
    Reaches [(4,18),(7,11)] 11 50 5180 :=
  run _ _ (by decide) ⟨rfl, rfl, rfl, rfl, trivial⟩

theorem noRows : Reaches [] 7 36 5180 := run _ _ (by decide) trivial

#print axioms late
#print axioms exhausted
#print axioms noRows
end Alias29.Images.Ring.Exit.Lookup.Example
