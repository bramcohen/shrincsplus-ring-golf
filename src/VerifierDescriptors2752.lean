import VerifierDescriptorTables
import VerifierDescriptorBounds

/-! Carry the actual descriptor reads through the divide and combine
memory frames. A row selected by the digest supplies the divisor
and the other three words for the next low-strip extraction. -/
namespace Alias29.U2752.Verifier.Descriptors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Combine (slot)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {p : Word} {r pos n m : Nat}

/-- Only the descriptor interval must remain unchanged. -/
def Same (s t : MachineState) :=
  ∀ a : Word, descriptors ≤ a.toNat → a.toNat < paths + 4*1152 → t.getMem a = s.getMem a

theorem Record.keep (d : Record s p r pos n m) (b : InTable p) (h : Same s t) :
    Record t p r pos n m := by
  have atOff (off : Word) (hi : off.toNat ≤ 24) :=
    h _ (b.word off hi).1 (b.word off hi).2
  have first := atOff 0 (by decide)
  rw [add_zero] at first
  exact ⟨first.trans d.radix, (atOff 8 (by decide)).trans d.start,
    (atOff 16 (by decide)).trans d.width, (atOff 24 (by decide)).trans d.modulus⟩

theorem Tables.keep (a : Tables s) (h : Same s t) : Tables t :=
  ⟨fun i => Record.keep (a.field i) (fixed_location i) h,
   fun k j => Record.keep (a.path k j) (path_location k j) h⟩

/-- The memory conclusion of FirstDivide.fromInput suffices. -/
theorem of_loader {kg sg : Image} {input : ShrincsGolf.Input size .verify}
    (h : ∀ a : Word, base ≤ a.toNat → t.getMem a =
      (initialState (submission kg sg image) .verify input).getMem a) :
    Tables t :=
  (initial kg sg input).keep fun a lo _ => h a (le_trans (by decide : base ≤ descriptors) lo)

theorem Tables.after_divide (a : Tables s) (h : FirstDivide.Frame s t) : Tables t :=
  a.keep fun p lo _ => h p (Or.inr (le_trans (by decide : 0x60cc ≤ descriptors) lo))

theorem Tables.after_combine (a : Tables s) (d : Combine.Done s t)
    (hi : (s.getReg .x13).toNat + 32 ≤ 0x6000) : Tables t := by
  apply a.keep
  intro p lo _
  exact d.frame p (Or.inr (hi.trans (le_trans (by decide : 0x6000 ≤ descriptors) lo)))

/-- A live dividend at the fixed loop uses the radix from data.
The descriptor pointer and all later records survive this division. -/
theorem Tables.divide (a : Tables s) (i : Fin 143) {x : Nat}
    (pc : s.pc = 5936) (active : FirstDivide.Active s m x)
    (cursor : s.getReg .x12 = slot descriptors i.val) :
    let d := (fixed (i.val+1)).getD 0 0
    ∃ t, Steps image s (FirstDivide.instructions m (x/d)) (FirstDivide.cycles m (x/d)) t ∧
      FirstDivide.Divided s t m d x ∧ t.getReg .x12 = slot descriptors i.val ∧ Tables t := by
  have fit := (fixed_bounds i).1
  have recd := a.field i
  obtain ⟨u, run, result⟩ := FirstDivide.run pc active fit.1 fit.2.1
    (by rw [cursor]; exact (fixed_location i).loads.1)
    (by rw [cursor]; exact Record.radix recd)
  refine ⟨u, run, result, ?_, a.after_divide result.frame⟩
  exact (result.regs _ (by decide)).trans cursor

/-- At the path divide the cursor now points into the selected row.
All four loads are valid, with the row's divisor and modulus. -/
theorem Tables.at_path (a : Tables s) (k : Fin 4) (j : Fin 36)
    (cursor : s.getReg .x12 = slot (pathBase k) j.val) :
    let xs := pathRow k.val
    let i := 4*j.val
    let p := s.getReg .x12
    InTable p ∧ Record s p (xs.getD i 0) (16648+104*j.val) 104 (Wire.pathMod k j) ∧
      0 < xs.getD i 0 ∧ xs.getD i 0 ≤ 2^28 := by
  have start : ∀ k : Fin 4, ∀ j : Fin 36,
      (pathRow k.val).getD (4*j.val+1) 0 = 16648+104*j.val := by decide +kernel
  have h := a.path k j
  unfold Path at h
  rw [start, Combine.path_width, (Wire.desc_path k j).2.2.2] at h
  rw [cursor]
  exact ⟨path_location k j, h, (path_bounds k j).1.1, (path_bounds k j).1.2.1⟩

theorem Selected.tables {k : Fin 4} (u : Selected s t k) (a : Tables s) : Tables t :=
  a.keep fun p _ _ => u.mem p

/-- The two threshold tests that supplied the profile word at 4392. -/
def profileIndex (a : Uniform2752.Digest.Accepted) : Fin 4 :=
  ⟨Locate.profileOf a, by unfold Locate.profileOf; dsimp only; split_ifs <;> decide⟩

theorem path_radix : ∀ k : Fin 4, ∀ j : Fin 36,
    (pathRow k.val).getD (4*j.val) 0 = pathRadix (Wire.pathMod k j) := by
  decide +kernel

/-- Each selected row starts with the owner field. The caller supplies
the fixed-loop exit, with the profile word saved by RingDigits.AtUnpack. -/
theorem Tables.enter_path (a : Uniform2752.Digest.Accepted) (tab : Tables s)
    {x : Nat} (active : FirstDivide.Active s m x) (pc : s.pc = 6192)
    (ptr : s.getReg .x12 = slot descriptors 143)
    (profile : s.getMem 4392 = BitVec.ofNat 64 (Locate.profileOf a)) :
    ∃ t, Steps image s 8 11 t ∧ Selected s t (profileIndex a) ∧
      FirstDivide.Active t m x ∧ Tables t ∧ InTable (t.getReg .x12) ∧
      Record t (t.getReg .x12) 33536 16648 104 256 := by
  obtain ⟨u, step, result⟩ := dispatch (k := profileIndex a) pc ptr profile
  have rows := result.tables tab
  obtain ⟨addr, recd, _⟩ := rows.at_path (profileIndex a) 0 result.descriptor
  have first : ∀ k : Fin 4, Wire.pathMod k 0 = 256 := by decide +kernel
  rw [path_radix, first] at recd
  exact ⟨u, step, result, result.active active, rows, addr, recd⟩

end Alias29.U2752.Verifier.Descriptors
