import LowerLeafFirstMark
import LeafMarkExit

/-! Copy the last three 24-byte chain endpoints into the lower
tree's triple array. HT1 has one more plain chain than HT0 and HT2. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (triples)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000


def copyEven : List (BitVec 32) :=
  [0x1b0e3a03,0x0141b023,0x1b8e3a03,0x0141b423,0x1c0e3a03,0x0141b823,0x1c8e3a03,
   0x0141bc23,0x1d0e3a03,0x0341b023,0x1d8e3a03,0x0341b423,0x1e0e3a03,0x0341b823,
   0x1e8e3a03,0x0341bc23,0x1f0e3a03,0x0541b023,0x04818193,0x00120213,0x001d8d93]

def copyCode : Layer → List (BitVec 32) | .ht1 => LeafMark.copyCode | _ => copyEven

private theorem copy_at (l : Layer) : CodeAt Signer.image (tailPC l) (copyCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev copy512.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 0x1f0#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 72#64)), r4 := (.bin .add (.reg .x4) (.c 1#64)), r20 := e1, r27 := (.bin .add (.reg .x27) (.c 1#64)) }, [(⟨(some (.reg .x3)), 64#64⟩, e1), (⟨(some (.reg .x3)), 56#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1e8#64)))), (⟨(some (.reg .x3)), 48#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1e0#64)))), (⟨(some (.reg .x3)), 40#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1d8#64)))), (⟨(some (.reg .x3)), 32#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1d0#64)))), (⟨(some (.reg .x3)), 24#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1c8#64)))), (⟨(some (.reg .x3)), 16#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1c0#64)))), (⟨(some (.reg .x3)), 8#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1b8#64)))), (⟨(some (.reg .x3)), 0#64⟩, (.ld (.bin .add (.reg .x28) (.c 0x1b0#64))))], [.valid ⟨(some (.reg .x3)), 64#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 48#64⟩, .ne ⟨(some (.reg .x28)), 0x1f0#64⟩ ⟨(some (.reg .x3)), 56#64⟩, .valid ⟨(some (.reg .x28)), 0x1f0#64⟩ 8, .valid ⟨(some (.reg .x3)), 56#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .ne ⟨(some (.reg .x28)), 0x1e8#64⟩ ⟨(some (.reg .x3)), 48#64⟩, .valid ⟨(some (.reg .x28)), 0x1e8#64⟩ 8, .valid ⟨(some (.reg .x3)), 48#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .ne ⟨(some (.reg .x28)), 0x1e0#64⟩ ⟨(some (.reg .x3)), 40#64⟩, .valid ⟨(some (.reg .x28)), 0x1e0#64⟩ 8, .valid ⟨(some (.reg .x3)), 40#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .ne ⟨(some (.reg .x28)), 0x1d8#64⟩ ⟨(some (.reg .x3)), 32#64⟩, .valid ⟨(some (.reg .x28)), 0x1d8#64⟩ 8, .valid ⟨(some (.reg .x3)), 32#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1d0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1d0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1d0#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .ne ⟨(some (.reg .x28)), 0x1d0#64⟩ ⟨(some (.reg .x3)), 24#64⟩, .valid ⟨(some (.reg .x28)), 0x1d0#64⟩ 8, .valid ⟨(some (.reg .x3)), 24#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1c8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1c8#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .ne ⟨(some (.reg .x28)), 0x1c8#64⟩ ⟨(some (.reg .x3)), 16#64⟩, .valid ⟨(some (.reg .x28)), 0x1c8#64⟩ 8, .valid ⟨(some (.reg .x3)), 16#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1c0#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .ne ⟨(some (.reg .x28)), 0x1c0#64⟩ ⟨(some (.reg .x3)), 8#64⟩, .valid ⟨(some (.reg .x28)), 0x1c0#64⟩ 8, .valid ⟨(some (.reg .x3)), 8#64⟩ 8, .ne ⟨(some (.reg .x28)), 0x1b8#64⟩ ⟨(some (.reg .x3)), 0#64⟩, .valid ⟨(some (.reg .x28)), 0x1b8#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8, .valid ⟨(some (.reg .x28)), 0x1b0#64⟩ 8]⟩, (.c 0x1054#64), .fuel, 21, 21⟩
theorem copy512 : (symRun { noAlias := true } copyEven 0x1000 21) = some copy512.res := by rfl
def copyBlock : Layer → Result | .ht1 => LeafMark.copy.res | _ => copy512.res

variable {l : Layer} {s t : MachineState} {f : Nat}

theorem triples_nat (hf : f ≤ 992) : (triples f).toNat = 0x80000 + 72*f :=
  Nat.mod_eq_of_lt (by omega)

private theorem copy_ok (l : Layer) (ends : s.getReg .x28 = 0x6000) (hf : f < 992)
    (dst : s.getReg .x3 = triples f) : (copyBlock l).obligs s := by
  have addr := triples_nat (Nat.le_of_lt hf)
  cases l <;> simp only [Result.obligs,copyBlock,copy512.res,LeafMark.copy.res,Oblig.all,
    Oblig.holds,Addr.eval,E.eval,ends,dst,BitVec.add_zero]
  all_goals repeat' apply And.intro
  all_goals first | decide | apply accessValid_of_nat | apply ne_of_apply_ne BitVec.toNat
  all_goals simp [BitVec.toNat_add,addr,MEMORY_BYTES]
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals omega

def source (l : Layer) (j : Nat) := BitVec.ofNat 64 (0x6000 + 24*(plain l+6) + 8*j)

structure Exported (l : Layer) (s t : MachineState) (f : Nat) : Prop where
  words : ∀ j : Nat, j < 9 →
    t.getMem (triples f + BitVec.ofNat 64 (8*j)) = s.getMem (source l j)
  frame : ∀ a, (∀ j : Nat, j < 9 → a ≠ triples f + BitVec.ofNat 64 (8*j)) →
    t.getMem a = s.getMem a

theorem Exported.outside (e : Exported l s t f) (hf : f < 992) (a : Word)
    (ha : a.toNat < 0x80000 + 72*f ∨ 0x80000 + 72*(f+1) ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  apply e.frame
  intro j hj eq
  rw [eq,BitVec.toNat_add,triples_nat (Nat.le_of_lt hf),BitVec.toNat_ofNat] at ha
  omega

theorem export_run (pc : s.pc = tailPC l) (ends : s.getReg .x28 = 0x6000) (hf : f < 992)
    (dst : s.getReg .x3 = triples f) :
    ∃ t, Steps Signer.image s 21 21 t ∧ t.pc = tailPC l + 84 ∧
      t.getReg .x3 = triples (f+1) ∧ t.getReg .x4 = s.getReg .x4 + 1 ∧
      t.getReg .x27 = s.getReg .x27 + 1 ∧ RegsPreserved [.x3,.x4,.x20,.x27] s t ∧
      Exported l s t f := by
  let r := copyBlock l
  let t := r.st.toState s (r.pc.eval s + (tailPC l - 0x1000#64))
  have ok := copy_ok l ends hf dst
  have run : Steps Signer.image s 21 21 t := by
    cases l
    case ht1 => exact symRun_reloc LeafMark.copy (by decide) (copy_at .ht1) s pc ok
    all_goals exact symRun_reloc copy512 (by decide) (copy_at _) s pc ok
  refine ⟨_,run,by cases l <;> rfl,?_,by cases l <;> rfl,by cases l <;> rfl,
    SymState.regsPreserved (st := r.st) (by cases l <;> rfl) s _,?_⟩
  · have inc : t.getReg .x3 = s.getReg .x3 + 72 := by cases l <;> rfl
    rw [inc,dst,triples,triples,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add _ 72]
    rfl
  · have mem (a : Word) : t.getMem a =
        if a = s.getReg .x3 + 64 then s.getMem (source l 8) else
        if a = s.getReg .x3 + 56 then s.getMem (source l 7) else
        if a = s.getReg .x3 + 48 then s.getMem (source l 6) else
        if a = s.getReg .x3 + 40 then s.getMem (source l 5) else
        if a = s.getReg .x3 + 32 then s.getMem (source l 4) else
        if a = s.getReg .x3 + 24 then s.getMem (source l 3) else
        if a = s.getReg .x3 + 16 then s.getMem (source l 2) else
        if a = s.getReg .x3 + 8 then s.getMem (source l 1) else
        if a = s.getReg .x3 + 0 then s.getMem (source l 0) else s.getMem a := by
      cases l <;> simp only [t,r,copyBlock,SymState.toState_getMem,LeafMark.copy.res,copy512.res,
        memEval_cons,memEval_nil,Addr.eval,E.eval,BinOp.eval,ends] <;> rfl
    simp only [dst] at mem
    constructor
    · intro j hj
      rw [mem]
      interval_cases j <;> simp
    · intro a ha
      rw [mem,if_neg (show a ≠ triples f + 64 from ha 8 (by decide)),
        if_neg (show a ≠ triples f + 56 from ha 7 (by decide)),
        if_neg (show a ≠ triples f + 48 from ha 6 (by decide)),
        if_neg (show a ≠ triples f + 40 from ha 5 (by decide)),
        if_neg (show a ≠ triples f + 32 from ha 4 (by decide)),
        if_neg (show a ≠ triples f + 24 from ha 3 (by decide)),
        if_neg (show a ≠ triples f + 16 from ha 2 (by decide)),
        if_neg (show a ≠ triples f + 8 from ha 1 (by decide)),
        if_neg (show a ≠ triples f + 0 from ha 0 (by decide))]

#print axioms export_run
end Alias29.U2752.LowerLeaf
