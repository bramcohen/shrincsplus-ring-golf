import Alias29JointPath
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
namespace Path
open Alias29.Images.Ring (code)

def CODE_restore := unpack 32 15 Sections.CODE_restore
def postClob := Reg.x3 :: Reg.x4 :: callerClob
def rdClob : List Reg := postClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
abbrev bQ.res : Result := eval% ((symRun {} ((code.drop 240).take 2) 0x3250#64 40).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bQ : (symRun {} ((code.drop 240).take 2) 0x3250#64 40) = some bQ.res := Eq.refl (some bQ.res)
#print axioms bQ
abbrev bN.res : Result := eval% ((symRun {} ((code.drop 242).take 7) 0x3258#64 40).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bN : (symRun {} ((code.drop 242).take 7) 0x3258#64 40) = some bN.res := Eq.refl (some bN.res)
#print axioms bN
abbrev bE.res : Result := eval% ((symRun {} ((code.drop 261).take 9) 0x32a4#64 40).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bE : (symRun {} ((code.drop 261).take 9) 0x32a4#64 40) = some bE.res := Eq.refl (some bE.res)
#print axioms bE
abbrev bF.res : Result := eval% ((symRun {} ((code.drop 268).take 2) 0x32c0#64 40).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bF : (symRun {} ((code.drop 268).take 2) 0x32c0#64 40) = some bF.res := Eq.refl (some bF.res)
#print axioms bF
abbrev bX.res : Result := eval% ((symRun {} ((CODE_restore.drop 3).take 12) 0x33c4#64 40).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bX : (symRun {} ((CODE_restore.drop 3).take 12) 0x33c4#64 40) = some bX.res := Eq.refl (some bX.res)
#print axioms bX
/-- The frame at `q` and the registers it keeps. -/
def saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 72, s.getReg .x24), (q + 64, s.getReg .x23), (q + 56, s.getReg .x22), (q + 48, s.getReg .x21), (q + 40, s.getReg .x20), (q + 32, s.getReg .x19),
    (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]
/-- Registers that `restore_s8` loads. -/
def backR : List Reg := .x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

theorem runX (u : MachineState) (hpc : u.pc = 0x33c4#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 80 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (a5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, Steps Sign.image u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved postClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o2 : bX.res.obligs u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 72 → accessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact valid8 (by omega) (by omega)
    simp only [Result.obligs, bX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 0 rfl (by decide), v 8 rfl (by decide), v 16 rfl (by decide), v 24 rfl (by decide), v 32 rfl (by decide), v 40 rfl (by decide), v 48 rfl (by decide),
      v 56 rfl (by decide), v 64 rfl (by decide), v 72 rfl (by decide)⟩
  have s2 := symRun_sound bX (CodeAt.sub Sections.sign_CODE_restore_at 3 12 (by decide)) u hpc o2
  have r2 : RegsPreserved backR u (bX.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ saves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2]; exact hs (q, s.getReg .x1) (by simp [saves])
  refine ⟨_, s2, ?_, fun r hr => ?_, fun x => rfl, r2⟩
  · change u.getMem (u.getReg .x2) &&& _ = _
    rw [ra]; rfl
  · by_cases c : r ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getReg .x5 = _
        rw [a5, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [saves])
      · exact ld 16 _ (by simp [saves])
      · exact ld 24 _ (by simp [saves])
      · exact ld 32 _ (by simp [saves])
      · exact ld 40 _ (by simp [saves])
      · exact ld 48 _ (by simp [saves])
      · exact ld 56 _ (by simp [saves])
      · exact ld 64 _ (by simp [saves])
      · exact ld 72 _ (by simp [saves])
    · rw [r2 r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: rdClob ++ [Reg.x24], x ∈ postClob ∨ x ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] := by decide
      exact (key r h).elim hr c


end Path

end Alias29.Images.FieldTree.Sr

