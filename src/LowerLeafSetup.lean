import TreeLeafPrf2752
import SignAttachedResult

/-! The HT0, HT1 and HT2 signer leaf entries. The last group of
each layer has eight leaves. The tree word is supplied in x11. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2000000

def base : Layer → Word | .ht0 => 0x3e08 | .ht1 => 0x491c | .ht2 => 0x5420
def layer : Layer → Nat | .ht0 => 0 | .ht1 => 1 | .ht2 => 2
def count : Layer → Nat | .ht1 => 992 | _ => 512
def groups : Layer → Nat | .ht1 => 83 | _ => 43
def size (l : Layer) (g : Nat) := min 12 (count l - 12*g)
def calls (l : Layer) (g : Nat) := size l g + 1
def capped (l : Layer) (g : Nat) := if g+1 = groups l then 0 else 1
def header (l : Layer) (g j : Nat) := packHdr0 TAG_PRF 0 (layer l) g j 0 0

def tagCode : Layer → List (BitVec 32)
  | .ht0 => [0x00100a93]
  | .ht1 => [0x00001ab7,0x001a8a93]
  | .ht2 => [0x00002ab7,0x001a8a93]
def countWord : Layer → BitVec 32 | .ht1 => 0x3e000393 | _ => 0x20000393
def code (l : Layer) :=
  ((TreeLeaf.code.take 27).set 11 (countWord l)) ++ tagCode l ++ TreeLeaf.code.drop 29
def setupLen : Layer → Nat | .ht0 => 14 | _ => 15
def prf : Layer → Word | .ht0 => 0x3e84 | .ht1 => 0x499c | .ht2 => 0x54a0
def coefficient (l : Layer) := prf l + 56
def leafPC (l : Layer) := coefficient l + 64

theorem code_at (l : Layer) : CodeAt Signer.image (base l) (code l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def groupCode (l : Layer) := ((code l).drop 7).take 9
private def fullCode := TreeLeaf.code.drop 16 |>.take 1
abbrev group512.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.c 0x200#64) (.reg .x4))
  let e1 : E := (.bin .remu (.reg .x4) (.c 12#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 (.c 12#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .divu (.reg .x4) (.c 12#64)), r7 := e2, r8 := e3, r27 := e1 }, [], []⟩, (.ite .ne e3 (.c 0#64) (.c 0x1028#64) (.c 0x1024#64)), .branch, 9, 15⟩
theorem group512 : (symRun {} (groupCode .ht0) 0x1000 9) = some group512.res := by rfl
abbrev group992.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.c 0x3e0#64) (.reg .x4))
  let e1 : E := (.bin .remu (.reg .x4) (.c 12#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 (.c 12#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .divu (.reg .x4) (.c 12#64)), r7 := e2, r8 := e3, r27 := e1 }, [], []⟩, (.ite .ne e3 (.c 0#64) (.c 0x1028#64) (.c 0x1024#64)), .branch, 9, 15⟩
theorem group992 : (symRun {} (groupCode .ht1) 0x1000 9) = some group992.res := by rfl

def groupBlock : Layer → Result | .ht1 => group992.res | _ => group512.res

structure Ready (l : Layer) (s : MachineState) (g : Nat) (tree : Word) : Prop where
  pc : s.pc = base l + 28
  dst : s.getReg .x3 = BitVec.ofNat 64 (0x80000 + 72*(12*g))
  leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g)
  zero : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  bytes : s.getReg .x11 = 64
  divisor : s.getReg .x26 = 131
  index : s.getMem 0x2008 = tree

variable {l : Layer} {s t : MachineState} {g : Nat} {tree : Word}

theorem start (pc : s.pc = base l) :
    ∃ t, Steps Signer.image s 7 7 t ∧ Ready l t 0 (s.getReg .x11) ∧
      RegsPreserved [.x3,.x4,.x5,.x10,.x11,.x26] s t ∧
      ∀ a, a ≠ 0x2008 → t.getMem a = s.getMem a := by
  have atStart : CodeAt Signer.image (base l) (TreeLeaf.code.take 7) := by
    have sub := CodeAt.sub (code_at l) 0 7 (by cases l <;> decide)
    simp only [show BitVec.ofNat 64 (4*0) = 0#64 by rfl, BitVec.add_zero] at sub
    cases l <;> exact sub
  have run := symRun_reloc TreeLeaf.enter rfl atStart s pc trivial
  refine ⟨_, run, ⟨bv_reloc_eq _ _ _ rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    SymState.regsPreserved rfl s _,fun a ha => ?_⟩
  change (if a = 0x2008 then s.getReg .x11 else s.getMem a) = _
  rw [if_neg ha]

theorem short (last : g+1 = groups l) : size l g = 8 := by
  cases l <;> simp [groups,count,size] at * <;> omega

theorem full (more : g+1 < groups l) : size l g = 12 := by
  cases l <;> simp [groups,count,size] at * <;> omega

theorem number (hg : g < groups l) : 12*g+size l g ≤ count l ∧ count l ≤ 992 := by
  cases l <;> simp [groups,count,size] at * <;> omega

theorem arithmetic (l : Layer) : ∀ g < groups l,
    let x := BitVec.ofNat 64 (12*g)
    let n := BitVec.ofNat 64 (count l)
    rv64_divu x 12#64 = BitVec.ofNat 64 g ∧ rv64_remu x 12#64 = 0#64 ∧
    ((if (n - x).ult 12#64 then (1 : Word) else 0) != 0#64) = decide (g+1 = groups l) ∧
    (if g+1 = groups l then n - x else 12) = BitVec.ofNat 64 (size l g) ∧
    ((BitVec.ofNat 64 g <<< (16 : Nat)) ||| BitVec.ofNat 64 (4096*layer l + 1)) =
      header l g 0 := by cases l <;> decide +kernel

structure Sized (l : Layer) (s t : MachineState) (g : Nat) : Prop where
  pc : t.pc = base l + 68
  index : t.getReg .x6 = BitVec.ofNat 64 g
  length : t.getReg .x7 = BitVec.ofNat 64 (size l g)
  position : t.getReg .x27 = 0
  regs : RegsPreserved [.x6,.x7,.x8,.x27] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem group_run (ready : Ready l s g tree) (hg : g < groups l) :
    ∃ t, Steps Signer.image s (9+capped l g) (15+capped l g) t ∧ Sized l s t g := by
  obtain ⟨div,modulo,last,len,-⟩ := arithmetic l g hg
  let r := groupBlock l
  let u := r.st.toState s (r.pc.eval s + (base l + 28 - 4096))
  have run : Steps Signer.image s 9 15 u := by
    have a := CodeAt.sub (code_at l) 7 9 (by cases l <;> decide)
    cases l with
    | ht0 => exact symRun_reloc group512 rfl a s ready.pc trivial
    | ht1 => exact symRun_reloc group992 rfl a s ready.pc trivial
    | ht2 => exact symRun_reloc group512 rfl a s ready.pc trivial
  have regs : RegsPreserved [.x6,.x7,.x8,.x27] s u :=
    SymState.regsPreserved (st := r.st) (by cases l <;> rfl) s _
  have mem : ∀ a, u.getMem a = s.getMem a := by cases l <;> exact fun _ => rfl
  have x6 : u.getReg .x6 = rv64_divu (s.getReg .x4) 12#64 := by cases l <;> rfl
  have x27 : u.getReg .x27 = rv64_remu (s.getReg .x4) 12#64 := by cases l <;> rfl
  have x7 : u.getReg .x7 = BitVec.ofNat 64 (count l) - s.getReg .x4 + u.getReg .x27 :=
    by cases l <;> rfl
  have branch : u.pc = (if (if (u.getReg .x7).ult 12#64 then (1 : Word) else 0) != 0#64
      then 0x1028#64 else 0x1024#64) + (base l + 28 - 4096) := by cases l <;> rfl
  rw [ready.leaf,div] at x6
  rw [ready.leaf,modulo] at x27
  rw [ready.leaf,x27,BitVec.add_zero] at x7
  simp only [x7,last,decide_eq_true_eq] at branch
  by_cases eq : g+1 = groups l
  · rw [if_pos eq] at branch len
    rw [capped,if_pos eq]
    exact ⟨_,run,branch.trans (bv_reloc_off _ 28 _ 68 (by decide)),x6,x7.trans len,x27,regs,mem⟩
  · rw [if_neg eq] at branch len
    rw [capped,if_neg eq]
    have fullAt : CodeAt Signer.image (base l + 64) fullCode := by
      have sub := CodeAt.sub (code_at l) 16 1 (by cases l <;> decide)
      cases l <;> exact sub
    have pc : u.pc = base l + 64 := branch.trans (bv_reloc_off _ 28 _ 64 (by decide))
    have more := symRun_reloc TreeLeaf.full rfl fullAt u pc trivial
    exact ⟨_,run.trans more,bv_reloc_off _ 64 0x1004 68 (by decide),x6,len,x27,
      regs.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (fun _ h => h) (by decide),mem⟩

#print axioms code_at
#print axioms group_run
end Alias29.U2752.LowerLeaf
