import PathUnpackTable
import PathExtract2752

/-! §3.4. All 36 siblings from the 2,752-byte input. Supply the
record base in x18. The caller must place the headers, unpack the high
digits into word four (zero-based), and choose the low strip layout.
No assumption on the contents of the low fields or digit words. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

open PathSlots (Slot address offset)
variable {s t : MachineState} {z : Bytes 2752} {l : Layout} {a base : Nat}
  {im : Image} {ws : List Nat}

def ids := List.finRange 36

/-- A single ADDI sets x21 for all of the signature reads. -/
def program (l : Layout) : Code := 0x40000a93 :: blocks l ids

theorem cycles (l : Layout) : (program l).length ≤ 757 := by
  have h := length l ids
  rw [program,List.length_cons]
  rw [show ids.length = 36 by rfl] at h
  omega

theorem header (out : Table s t a ids l z) (area : Area a) (i : Fin 36)
    (o : Nat) (low : o < 16) : t.getMem (cell a i o) = s.getMem (cell a i o) := by
  refine out.keep _ fun j _ => ?_
  by_cases h : i = j
  · subst j
    have diff (u : Nat) (hu : u ≤ 32) (high : 16 ≤ u) : cell a i o ≠ cell a i u := by
      intro eq
      have e := congrArg BitVec.toNat eq
      rw [area.val i.isLt (by omega),area.val i.isLt hu] at e
      omega
    exact ⟨diff _ (by decide) le_rfl,diff _ (by decide) (by decide),diff _ le_rfl (by decide)⟩
  · exact other area h (by omega)

/-- Widths and offsets are parameters. This covers strips with
nonuniform widths and fields crossing either one or two boundaries. -/
def strip (base : Nat) (ws : List Nat) (len : ws.length = 36)
    (inside : base+ws.sum ≤ 22016) (widths : ∀ i : Fin 36, 64 < ws.getD i.val 0 ∧ ws.getD i.val 0 < 128) :
    Layout := fun i =>
  ⟨base + offset ws i,ws.getD i 0,by
    have h := PathSlots.field_end ws i (by rw [len]; exact i.isLt)
    omega, (widths i).1,(widths i).2⟩

theorem run (hc : CodeAt im s.pc (program l)) (area : Area a)
    (hz : readBuffer s 80 2752 = z) (base : s.getReg .x18 = BitVec.ofNat 64 a) :
    ∃ t, Steps im s (program l).length (program l).length t ∧ (program l).length ≤ 757 ∧
      t.pc = s.pc + BitVec.ofNat 64 (4*(program l).length) ∧
      (∀ i, i ∉ [Reg.x21,.x28,.x29,.x30,.x31] → t.getReg i = s.getReg i) ∧
      Table s t a ids l z := by
  let v := execInstrBr s (.ADDI .x21 .x0 1024)
  have init : Steps im s 1 1 v := .step (hc.fetch s rfl) rfl (.refl _)
  obtain ⟨t,rest,out⟩ := expand (s := v) hc.tail area (show ids.Nodup by decide +kernel) hz base rfl
  refine ⟨t,?_,cycles _,?_,?_,out.input,out.saved,out.keep⟩
  · rw [program,List.length_cons,Nat.add_comm]
    exact init.trans rest.steps
  · change t.pc = s.pc + BitVec.ofNat 64 (4*((blocks l ids).length+1))
    rw [rest.pc,Nat.mul_add,Nat.mul_one,Nat.add_comm _ 4,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  · intro i hi
    rw [List.mem_cons,not_or] at hi
    rw [rest.regs i hi.2]
    simp only [v,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.1)]

theorem saved (out : Table s t a ids l z) (i : Fin 36) :
    Saved t a i (sibling l z s a i) :=
  out.saved i (by simp [ids])

/-- On a contiguous strip the low portion is precisely the mixed-radix
digit at the address of the local path slot. -/
theorem wire {b d : Fin 2} (j : Slot b d) (hz : readBuffer s 80 2752 = z)
    (len : ws.length = 36) (inside : base+ws.sum ≤ 22016)
    (widths : ∀ i : Fin 36, 64 < ws.getD i.val 0 ∧ ws.getD i.val 0 < 128)
    (out : Table s t a ids (strip base ws len inside widths) z) :
    let i := address j
    let f := strip base ws len inside widths i
    let x := sibling (strip base ws len inside widths) z s a i
    Saved t a i x ∧ PathSlots.digit (PathSlots.radices ws)
      (digits ws (z.extractLsb' base ws.sum)) i = some (x.extractLsb' 0 f.n).toNat := by
  let i := address j
  let f := strip base ws len inside widths i
  have lo : (sibling (strip base ws len inside widths) z s a i).extractLsb' 0 f.n =
      z.extractLsb' f.p f.n := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [sibling,BitVec.getLsbD_extractLsb',Nat.zero_add,bit _ _ _ _ (by have := f.narrow; omega),
      BitVec.getLsbD_extractLsb']
    rw [if_pos hk]
  refine ⟨saved out _,?_⟩
  rw [lo,← read_eq hz f.inside]
  exact (PathMemory.slot len inside hz j).2.2.2

/-- A contiguous strip achieving the cycle ceiling, followed by a strip
whose final field ends at bit 22016 and needs only two input words. -/
theorem examples :
    (program (strip 63 (List.replicate 36 127) (by decide)
      (by decide) (by decide +kernel))).length = 757 ∧
    (program (strip 17696 (List.replicate 36 120) (by decide)
      (by decide) (by decide +kernel))).length = 718 ∧
    (code 35 (22016-120) 120).length = 18 := by
  decide +kernel

#print axioms examples
#print axioms header
#print axioms cycles
#print axioms run
#print axioms wire
end Alias29.U2752.PathUnpack
