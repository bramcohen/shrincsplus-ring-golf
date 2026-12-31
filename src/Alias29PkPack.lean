import Alias29PkMath
import Alias29DpMath
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 6400
set_option linter.unusedSimpArgs false
open Dp
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]
def CODE_pk_chain := window Sections.CODE_kg_root 0 82
theorem memEval_eq_of_ne (s : MachineState) (ws : SymMem) (a : Word)
  (h : ∀ kv ∈ ws, a ≠ kv.1.eval s) : memEval s ws a = s.getMem a := by
 induction ws with
 | nil => rfl
 | cons kv ws ih =>
   simp only [memEval]
   rw [if_neg (h kv (by simp))]
   exact ih (fun kv' hkv' => h kv' (by simp [hkv']))
theorem SymState.memEqOutside {ranges : List (Nat × Nat)} {st : SymState}
  (s : MachineState) (pc : Word)
  (h : ∀ kv ∈ st.mem, ∀ a : Word,
    (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → a ≠ kv.1.eval s) :
  MemEqOutside ranges s (st.toState s pc) := fun a ha => by
 rw [SymState.toState_getMem]
 exact memEval_eq_of_ne s st.mem a (fun kv hkv => h kv hkv a ha)
def allClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
abbrev pc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (CODE_pk_chain.drop i).take n
variable {im : Image} {base : Word}
shrincs_block p47 := symRun ⟨true⟩ (part 47 11) 0x1000#64 60
shrincs_block p58 := symRun ⟨true⟩ (part 58 9) 0x1000#64 60
shrincs_block p67 := symRun ⟨true⟩ (part 67 5) 0x1000#64 60
shrincs_block p72 := symRun ⟨true⟩ (part 72 3) 0x1000#64 60
shrincs_block p75 := symRun ⟨true⟩ (part 75 2) 0x1000#64 60
shrincs_block p77 := symRun ⟨true⟩ (part 77 5) 0x1000#64 60
end Alias29.Images.Pk
