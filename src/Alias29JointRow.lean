import Alias29JointLoopSpec
import Alias29SrRead
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf OracleComp OracleSpec

/-! ### Lists -/

/-- `offP` on two lists. -/
theorem offP_append (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) (qs : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (n j : Nat), offP c A k l r (ps ++ qs) n j = (offP c A k l r ps n j >>= fun
    | .inl o => pure (.inl o)
    | .inr (n, j) => offP c A k l r qs n j)
  | [], n, j => by simp [offP]
  | p :: ps, n, j => by
    simp only [List.cons_append, offP, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offP_append c A k l r qs ps (n - 1) (A.left j a)

/-- Pairs that the first phase has offered. -/
def oldN (st : Nat) (ps : List (Nat × Nat)) : Nat := (ps.filter fun p => !newI st p).length
/-- The others. -/
def newN (st : Nat) (ps : List (Nat × Nat)) : Nat := (ps.filter (newI st)).length

theorem oldN_append (st : Nat) (ps qs : List (Nat × Nat)) : oldN st (ps ++ qs) = oldN st ps + oldN st qs := by simp [oldN]
theorem newN_append (st : Nat) (ps qs : List (Nat × Nat)) : newN st (ps ++ qs) = newN st ps + newN st qs := by simp [newN]
theorem cons_new {st : Nat} {p : Nat × Nat} (h : newI st p = true) (ps : List (Nat × Nat)) : oldN st (p :: ps) = oldN st ps ∧ newN st (p :: ps) = newN st ps + 1 := by simp [oldN, newN, h]
theorem cons_old {st : Nat} {p : Nat × Nat} (h : newI st p = false) (ps : List (Nat × Nat)) : oldN st (p :: ps) = oldN st ps + 1 ∧ newN st (p :: ps) = newN st ps := by simp [oldN, newN, h]

theorem newI_iff {st x y : Nat} : newI st (x, y) = false ↔ x < (st + 1) / 2 ∧ y < st / 2 := by simp [newI]

end Alias29.Images.FieldTree.Sr
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire Alias29.Images.FieldTree.Sr
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Blocks -/

abbrev u2P (i : Nat) : Word := Sign.PC_CODE_u2_root + BitVec.ofNat 64 (4 * i)
abbrev u2K (i n : Nat) : List (BitVec 32) := (CODE_u2_root.drop i).take n
theorem u2_steps (i n : Nat) {r : Result} (h : symRun {} (u2K i n) (u2P i) 60 = some r) (hin : i + n ≤ CODE_u2_root.length) (s : MachineState)
    (hpc : s.pc = u2P i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub Sections.sign_CODE_u2_root_at i n hin) s hpc ho

abbrev yA.res : Result := eval% ((symRun {} (u2K 47 7) (u2P 47) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yA : (symRun {} (u2K 47 7) (u2P 47) 60) = some yA.res := Eq.refl (some yA.res)
#print axioms yA
abbrev yB.res : Result := eval% ((symRun {} (u2K 54 1) (u2P 54) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yB : (symRun {} (u2K 54 1) (u2P 54) 60) = some yB.res := Eq.refl (some yB.res)
#print axioms yB
abbrev yC.res : Result := eval% ((symRun {} (u2K 55 1) (u2P 55) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yC : (symRun {} (u2K 55 1) (u2P 55) 60) = some yC.res := Eq.refl (some yC.res)
#print axioms yC
abbrev yD.res : Result := eval% ((symRun {} (u2K 56 1) (u2P 56) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yD : (symRun {} (u2K 56 1) (u2P 56) 60) = some yD.res := Eq.refl (some yD.res)
#print axioms yD
abbrev yE.res : Result := eval% ((symRun {} (u2K 57 1) (u2P 57) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yE : (symRun {} (u2K 57 1) (u2P 57) 60) = some yE.res := Eq.refl (some yE.res)
#print axioms yE
abbrev yF.res : Result := eval% ((symRun {} (u2K 58 1) (u2P 58) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yF : (symRun {} (u2K 58 1) (u2P 58) 60) = some yF.res := Eq.refl (some yF.res)
#print axioms yF
abbrev yG.res : Result := eval% ((symRun {} (u2K 59 1) (u2P 59) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem yG : (symRun {} (u2K 59 1) (u2P 59) 60) = some yG.res := Eq.refl (some yG.res)
#print axioms yG
abbrev zA.res : Result := eval% ((symRun {} (u2K 60 7) (u2P 60) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem zA : (symRun {} (u2K 60 7) (u2P 60) 60) = some zA.res := Eq.refl (some zA.res)
#print axioms zA
abbrev xA.res : Result := eval% ((symRun {} (u2K 28 1) (u2P 28) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem xA : (symRun {} (u2K 28 1) (u2P 28) 60) = some xA.res := Eq.refl (some xA.res)
#print axioms xA
abbrev xB.res : Result := eval% ((symRun {} (u2K 29 7) (u2P 29) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem xB : (symRun {} (u2K 29 7) (u2P 29) 60) = some xB.res := Eq.refl (some xB.res)
#print axioms xB
abbrev xC.res : Result := eval% ((symRun {} (u2K 36 4) (u2P 36) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem xC : (symRun {} (u2K 36 4) (u2P 36) 60) = some xC.res := Eq.refl (some xC.res)
#print axioms xC
abbrev xD.res : Result := eval% ((symRun {} (u2K 40 7) (u2P 40) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem xD : (symRun {} (u2K 40 7) (u2P 40) 60) = some xD.res := Eq.refl (some xD.res)
#print axioms xD
abbrev bA.res : Result := eval% ((symRun {} (u2K 0 9) (u2P 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bA : (symRun {} (u2K 0 9) (u2P 0) 60) = some bA.res := Eq.refl (some bA.res)
#print axioms bA
abbrev bB.res : Result := eval% ((symRun {} (u2K 9 2) (u2P 9) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bB : (symRun {} (u2K 9 2) (u2P 9) 60) = some bB.res := Eq.refl (some bB.res)
#print axioms bB
abbrev bC.res : Result := eval% ((symRun {} (u2K 11 2) (u2P 11) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bC : (symRun {} (u2K 11 2) (u2P 11) 60) = some bC.res := Eq.refl (some bC.res)
#print axioms bC
abbrev bD.res : Result := eval% ((symRun {} (u2K 13 6) (u2P 13) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bD : (symRun {} (u2K 13 6) (u2P 13) 60) = some bD.res := Eq.refl (some bD.res)
#print axioms bD
abbrev bE.res : Result := eval% ((symRun {} (u2K 19 4) (u2P 19) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bE : (symRun {} (u2K 19 4) (u2P 19) 60) = some bE.res := Eq.refl (some bE.res)
#print axioms bE
abbrev bF.res : Result := eval% ((symRun {} (u2K 23 3) (u2P 23) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bF : (symRun {} (u2K 23 3) (u2P 23) 60) = some bF.res := Eq.refl (some bF.res)
#print axioms bF
abbrev bG.res : Result := eval% ((symRun {} (u2K 26 2) (u2P 26) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem bG : (symRun {} (u2K 26 2) (u2P 26) 60) = some bG.res := Eq.refl (some bG.res)
#print axioms bG
abbrev hU.res : Result := eval% ((symRun {} (uhC 21 3) (uhP 21) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hU : (symRun {} (uhC 21 3) (uhP 21) 60) = some hU.res := Eq.refl (some hU.res)
#print axioms hU

/-! ### One pair -/

theorem ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true ↔ a < b := by
  simp only [BitVec.ult, decide_eq_true_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem fld48u (w : Word) : w >>> 48 = BitVec.ofNat 64 (w.toNat / 2 ^ 48 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

/-- `lwu` from an aligned dword: its low 32 bits. -/
theorem lwu0 (w : Word) : (extractWord32 w 0).zeroExtend 64 = (w <<< 32) >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractWord32, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `lhu` at byte 6 of an aligned dword: its top 16 bits. -/
theorem lhu3 (w : Word) : (extractHalfword w 3).zeroExtend 64 = w >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem av4 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 4 = true :=
  accessValid_of_nat _ 4 (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

theorem av2 {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 (n + 6)) 2 = true :=
  accessValid_of_nat _ 2 (by have hm : MEMORY_BYTES = 2 ^ 24 := rfl; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-- Address and next link of the partner `y`, then the test of `newI`. -/
theorem y_run (s : MachineState) (hpc : s.pc = u2P 47) (EB x y A B : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (y + 1))
    (h2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)) (hA : s.getReg .x24 = BitVec.ofNat 64 A) (hB : s.getReg .x22 = BitVec.ofNat 64 B) (hx : x < 2 ^ 32) (hA' : A < 2 ^ 63) (hB' : B < 2 ^ 63)
    (h8 : EB % 8 = 0) (hE : EB + 24 * y + 24 ≤ 2 ^ 24) : ∃ t k, Steps Sign.image s k k t ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) ∧ t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) ∧
      RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if x < A ∧ y < B then (if fld 48 s EB y = 0 then t.pc = u2P 60 ∧ k = 10 else t.pc = u2P 47 ∧ k = 9) else t.pc = Sign.PC_CODE_u_offer ∧ t.getReg .x1 = u2P 58 ∧ k ≤ 10 := by
  have e : (s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * y) := by
    rw [h0, t24, show 24 * (y + 1) = 24 * y + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * y) + 16#64 = BitVec.ofNat 64 (EB + 24 * y + 16) := (BitVec.ofNat_add ..).symm
  have fl : fld 48 s EB y < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have sA : Steps Sign.image s 7 7 _ := u2_steps 47 7 yA (by decide) s hpc (by
    have v2 : accessValid ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 22#64) 2 = true := by
      rw [e, show BitVec.ofNat 64 (EB + 24 * y) + 22#64 = BitVec.ofNat 64 (EB + 24 * y + 16 + 6) from (BitVec.ofNat_add ..).symm]; exact av2 (by omega) (by omega)
    have al : ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25).toNat % 8 = 0 := by rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, v2⟩)
  have a21 : (yA.res.toState s).getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) := e
  have a8 : (yA.res.toState s).getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) := by
    change (extractHalfword (s.getMem ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 16#64)) 3).zeroExtend 64 = _
    rw [lhu3, e, e16, fld48u]; rfl
  have a7 : (yA.res.toState s).getReg .x7 = BitVec.ofNat 64 (y + 1) := by simp only [Result.toState_getReg, yA.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, h0]
  have aP : (yA.res.toState s).pc = if A < x + 1 then u2P 57 else u2P 54 := by
    have : (yA.res.toState s).pc = if ((s.getReg .x24).ult (s.getReg .x18)) = true then u2P 57 else u2P 54 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, hA, h2]; exact if_congr (ult_iff (by omega) (by omega)) rfl rfl
  have aR : RegsPreserved [.x7, .x8, .x21] s (yA.res.toState s) := SymState.regsPreserved rfl s _
  have aM : ∀ a, (yA.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize yA.res.toState s = u at *
  -- the jump to `u_offer`
  have new : ∀ (v : MachineState) (k : Nat), k ≤ 9 → Steps Sign.image s k k v → v.pc = u2P 57 → (∀ r, v.getReg r = u.getReg r) → (∀ a, v.getMem a = u.getMem a) →
      ∃ t k, Steps Sign.image s k k t ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) ∧ t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧
        (∀ a, t.getMem a = s.getMem a) ∧ t.pc = Sign.PC_CODE_u_offer ∧ t.getReg .x1 = u2P 58 ∧ k ≤ 10 := fun v k hk sv pv rv mv => by
    have sE : Steps Sign.image v 1 1 _ := u2_steps 57 1 yE (by decide) v pv (by simp [Result.obligs, yE.res, Oblig.all])
    have eR : RegsPreserved [.x1] v (yE.res.toState v) := SymState.regsPreserved rfl v _
    refine ⟨_, k + 1, sv.trans sE, by rw [eR _ (by decide), rv, a21], by rw [eR _ (by decide), rv, a8], fun r hr => ?_, fun a => (SymState.memEq_of_nil rfl v _ a).trans ((mv a).trans (aM a)),
      by simp only [Result.toState_pc, yE.res, E.eval] <;> decide, by simp only [Result.toState_getReg, yE.res, RegFile.get, E.eval] <;> decide, by omega⟩
    rw [eR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide) r hr, rv, aR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide) r hr]
  by_cases c1 : A < x + 1
  · rw [if_pos c1] at aP
    simp only [if_neg (show ¬ (x < A ∧ y < B) by omega)]
    exact new u 7 (by decide) sA aP (fun _ => rfl) fun _ => rfl
  rw [if_neg c1] at aP
  have sB : Steps Sign.image u 1 1 _ := u2_steps 54 1 yB (by decide) u aP (by simp [Result.obligs, yB.res, Oblig.all])
  have bP : (yB.res.toState u).pc = if B < y + 1 then u2P 57 else u2P 55 := by
    have : (yB.res.toState u).pc = if ((u.getReg .x22).ult (u.getReg .x7)) = true then u2P 57 else u2P 55 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, aR _ (by decide), hB, a7]; exact if_congr (ult_iff (by omega) (by omega)) rfl rfl
  have bR : ∀ r, (yB.res.toState u).getReg r = u.getReg r := fun r => SymState.regsPreserved (clob := []) rfl u _ r (by simp)
  have bM : ∀ a, (yB.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  generalize yB.res.toState u = v at *
  by_cases c2 : B < y + 1
  · rw [if_pos c2] at bP
    simp only [if_neg (show ¬ (x < A ∧ y < B) by omega)]
    exact new v 8 (by decide) (sA.trans sB) bP bR bM
  rw [if_neg c2] at bP
  simp only [if_pos (show x < A ∧ y < B by omega)]
  have sC : Steps Sign.image v 1 1 _ := u2_steps 55 1 yC (by decide) v bP (by simp [Result.obligs, yC.res, Oblig.all])
  have cP : (yC.res.toState v).pc = if fld 48 s EB y = 0 then u2P 56 else u2P 47 := by
    simp only [Result.toState_pc, yC.res, E.eval, CmpOp.eval, bR, a8, bne_iff_ne]
    by_cases d : fld 48 s EB y = 0
    · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
    · rw [if_neg d, if_pos (ofN_ne (by omega) (by decide) d)] <;> decide
  have cR : ∀ r, (yC.res.toState v).getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
  have cM : ∀ a, (yC.res.toState v).getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  generalize yC.res.toState v = w at *
  have rw' : ∀ r, w.getReg r = u.getReg r := fun r => (cR r).trans (bR r)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => by rw [cM, bM, aM]
  have aR' := aR.mono (c₂ := [.x1, .x7, .x8, .x21]) (by decide)
  by_cases d : fld 48 s EB y = 0
  · rw [if_pos d] at cP
    have sD : Steps Sign.image w 1 1 _ := u2_steps 56 1 yD (by decide) w cP (by simp [Result.obligs, yD.res, Oblig.all])
    have dR : ∀ r, (yD.res.toState w).getReg r = w.getReg r := fun r => SymState.regsPreserved (clob := []) rfl w _ r (by simp)
    refine ⟨_, 10, ((sA.trans sB).trans sC).trans sD, by rw [dR, rw', a21], by rw [dR, rw', a8], fun r hr => by rw [dR, rw', aR' r hr], fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a), ?_⟩
    rw [if_pos d]; exact ⟨by simp only [Result.toState_pc, yD.res, E.eval] <;> decide, rfl⟩
  · rw [if_neg d] at cP
    refine ⟨w, 9, (sA.trans sB).trans sC, by rw [rw', a21], by rw [rw', a8], fun r hr => by rw [rw', aR' r hr], mw, ?_⟩
    rw [if_neg d]; exact ⟨cP, rfl⟩

/-- The two tests after an offer. -/
theorem yF_run (s : MachineState) (hpc : s.pc = u2P 58) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps Sign.image s k k t ∧ t.pc = (if n = 0 then ufP else if q = 0 then u2P 60 else u2P 47) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps Sign.image s 1 1 _ := u2_steps 58 1 yF (by decide) s hpc (by simp [Result.obligs, yF.res, Oblig.all])
  have pB : (yF.res.toState s).pc = if n = 0 then ufP else u2P 59 := by
    simp only [Result.toState_pc, yF.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (yF.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (yF.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize yF.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps Sign.image u 1 1 _ := u2_steps 59 1 yG (by decide) u pB (by simp [Result.obligs, yG.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, yG.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide

/-! ### One row -/

/-- At `u2_y`: the partners `ys` of the left entry `x` are left. `A`, `B`: entries that the first phase has read. -/
structure R2 (U : Up) (F EB N : Nat) (P : Nat → Node) (v : Node) (x A B : Nat) (ys : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (UB + 32) s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ys)
  ch : Chain 48 s EB ys
  fx : Val s (UB + 16) v
  pt : ub s 136 = BitVec.ofNat 64 (UB + 32)
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ y < N, Val s (EB + 24 * y) (P y)
  s2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)
  s8 : s.getReg .x24 = BitVec.ofNat 64 A
  s6 : s.getReg .x22 = BitVec.ofNat 64 B

theorem fixA32 : fixA (UB + 32) = UB + 16 := by decide

variable {U : Up} {F EB N x A B : Nat} {P : Nat → Node} {v : Node}

theorem R2.next (g : GP U F (UB + 32) EB N) {y : Nat} {ys : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : R2 U F EB N P v x A B (y :: ys) n j s) (hy : ∀ z ∈ y :: ys, z < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 48 s EB y)) (hm : MemEqOutside (offR F (UB + 32)) s t) (oc : OC U (UB + 32) t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : R2 U F EB N P v x A B ys n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have o := lp_out g hm
  rw [fixA32] at o
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun z hz => o _ (by omega)) ys (fun z hz => hy z (by simp [hz])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun z hz => ⟨(o _ (by omega)).trans (h.vs z hz).1, (o _ (by omega)).trans (h.vs z hz).2.1, (h.vs z hz).2.2⟩,
    (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s8, (hr _ (by decide)).trans h.s6⟩

/-- End of a row. -/
def YPost (U : Up) (F EB : Nat) (P : Nat → Node) (x st : Nat) (ys : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved luClob s t ∧ MemEqOutside (offR F (UB + 32)) s t ∧
  match r with
  | .inr (n', j') => t.pc = u2P 60 ∧ OC U (UB + 32) t ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ j' ≤ j ∧
      κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 13800 * (j - j')
  | .inl none => t.pc = ufP ∧ m ≤ n ∧ κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = Sign.PC_CODE_u_hit ∧ m ≤ n ∧ κ ≤ 10 * oldN st (ys.map fun y => (x, y)) + 60 * m + 1 + 13800 * (j + 1) ∧
      (∃ y ∈ ys, p = (x, y) ∧ newI st (x, y) = true ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * y) ∧ Val t (UB + 32) (P y)) ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem YPost.next {st y : Nat} {ys : List Nat} {n n1 j j1 m1 e : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR F (UB + 32)) s s1) (he : oldN st ((y :: ys).map fun y => (x, y)) = e + oldN st (ys.map fun y => (x, y))) (hn : n1 + m1 = n) (hj : j1 ≤ j)
    (hκ : κ1 ≤ 10 * e + 60 * m1 + 13800 * (j - j1)) (h : YPost U F EB P x st ys n1 j1 s1 t r κ m) : YPost U F EB P x st (y :: ys) n j s t r (κ1 + κ) (m1 + m) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun z hz => (a2 z hz).trans (hm z hz), ?_⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨b1, b2, b3⟩ := a3; exact ⟨b1, by omega, by rw [he]; omega⟩
  · obtain ⟨b1, b2, b3, ⟨z, b4, b5⟩, b6⟩ := a3; exact ⟨b1, by omega, by rw [he]; omega, ⟨z, by simp [b4], b5⟩, b6⟩
  · obtain ⟨b1, b0, b2, b3, b4, b5, b7, b8⟩ := a3; exact ⟨b1, b0, b2, b3, b4, by omega, by omega, by rw [he]; omega⟩

theorem bud3 {O n j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 13800 * (j - j1)) : 2 + (10 * O + 60 * n + 1 + 13800 * (j1 + 1)) ≤ 10 * O + 60 * (n + 1) + 1 + 13800 * (j + 1) - 10 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega

theorem OC.same {pt : Nat} {s t : MachineState} (h : OC U pt s) (r : ∀ q ∈ [Reg.x5, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x27], t.getReg q = s.getReg q) : OC U pt t :=
  ⟨(r _ (by decide)).trans h.t0, (r _ (by decide)).trans h.a0, (r _ (by decide)).trans h.a1, (r _ (by decide)).trans h.a2, (r _ (by decide)).trans h.a3, (r _ (by decide)).trans h.a4,
    (r _ (by decide)).trans h.a5, (r _ (by decide)).trans h.a6, (r _ (by decide)).trans h.a7, (r _ (by decide)).trans h.s1, (r _ (by decide)).trans h.s7, (r _ (by decide)).trans h.s11⟩

/-- **One row of the second phase.** -/
theorem row_run (g : GP U F (UB + 32) EB N) {c : Ctx} {k st : Nat} {l r : PSt} (hx : x < 2 ^ 32) (hst : st < 2 ^ 17) (hq : ∀ y < N, c.ask k 0 0 (l.at' x) (r.at' y) = msgQ U (UB + 32) v (P y)) :
    ∀ (ys : List Nat) (n j : Nat) (s : MachineState), ys ≠ [] → s.pc = u2P 47 → R2 U F EB N P v x ((st + 1) / 2) (st / 2) ys n j s → (∀ y ∈ ys, y < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt Sign.image s (offP c (accU (skipOK U.y) U.y U.cr) k l r ((ys.map fun y => (x, y)).filter (newI st)) n j) (10 * oldN st (ys.map fun y => (x, y)) + 60 * n + 1 + 13800 * (j + 1))
        (YPost U F EB P x st ys n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | y :: ys, 0, _, _, _, _, _, _, h, _, _ => by omega
  | y :: ys, n + 1, j, s, _, hpc, h, hy, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo; have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have y1 := hy y (by simp)
    have hys : ∀ z ∈ ys, z < 2 ^ 16 := fun z hz => (hy z (by simp [hz])).trans g6
    have hdl : hd1 ys < 2 ^ 64 := lt_of_le_of_lt (chain_hd hys) (by decide)
    have h0 : hd1 ys = 0 ↔ ys = [] := by cases ys <;> simp [hd1]
    obtain ⟨u, ku, su, u21, u8, ru, mu, H0⟩ := y_run s hpc EB x y _ _ h.s9 h.s0 h.s2 h.s8 h.s6 hx (by omega) (by omega) g5 (by omega)
    have ru' : RegsPreserved luClob s u := ru.mono (by decide)
    have mu' : MemEqOutside (offR F (UB + 32)) s u := fun a _ => mu a
    have ocu : OC U (UB + 32) u := h.oc.same fun q hq => ru q (by revert hq; cases q <;> decide)
    have u26 : u.getReg .x26 = BitVec.ofNat 64 (n + 1) := (ru _ (by decide)).trans h.n
    by_cases old : x < (st + 1) / 2 ∧ y < st / 2
    · -- an old pair
      rw [if_pos old, h.ch.1] at H0
      have ni : newI st (x, y) = false := newI_iff.2 old
      have e1 := (cons_old ni (ys.map fun y => (x, y))).1
      rw [List.map_cons, List.filter_cons_of_neg (by simp [ni]), e1]
      by_cases e : ys = []
      · subst e
        rw [if_pos (show hd1 [] = 0 from rfl)] at H0
        obtain ⟨pu, rfl⟩ := H0
        simp only [List.map_nil, List.filter_nil, offP]
        refine (Amt.steps (k1 := 11) (K := 0) su (by decide) (by decide) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
        exact ⟨ru', mu', pu, ocu, u26, (mu _).trans h.j, by omega, rfl, le_rfl, by rw [List.map_cons, e1]; omega⟩
      · rw [if_neg (by rwa [h0])] at H0
        obtain ⟨pu, rfl⟩ := H0
        obtain ⟨Z, hZ⟩ : ∃ Z, Z = 10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 13800 * (j + 1) := ⟨_, rfl⟩
        refine Amt.mono (Q := YPost U F EB P x st (y :: ys) (n + 1) j s) (Amt.steps (k1 := 10) (K := Z) su (by decide) (by decide) ?_) (by omega) (fun _ _ _ _ _ h => h)
        rw [hZ]
        refine (row_run g hx hst hq ys (n + 1) j u e pu (h.next g hy ru' u8 mu' ocu u26 ((mu _).trans h.j)) (fun z hz => hy z (by simp [hz])) (by omega) hn hj).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := YPost.next (y := y) (m1 := 0) (e := 1) (n := n + 1) (κ1 := 10) ru' mu' (by rw [List.map_cons, e1, Nat.add_comm]) (Nat.add_zero (n + 1)) le_rfl (Nat.le_add_right _ _) h'
        rwa [Nat.zero_add] at this
    -- an offer
    rw [if_neg old] at H0
    obtain ⟨pu, u1, hku⟩ := H0
    have ni : newI st (x, y) = true := by rw [← Bool.not_eq_false, newI_iff]; exact old
    have e1 := (cons_new ni (ys.map fun y => (x, y))).1
    have one := oneSpec_SG u U F (UB + 32) (EB + 24 * y) n j v (P y) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((ru _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs y y1).1, (mu _).trans (h.vs y y1).2.1, (h.vs y y1).2.2⟩
      (by rw [fixA32]; exact ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩) u26 (by omega) ((mu _).trans h.j) hj
    have hc1 : cW1 = 13800 := rfl
    rw [List.map_cons, List.filter_cons_of_pos ni, e1]
    simp only [offP, hq y y1]
    have hfin : ∀ (t : MachineState) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR F (UB + 32)) u t → j1 ≤ j → κ ≤ 48 + 13800 * (j - j1) →
        t.pc = u.getReg .x1 → OC U (UB + 32) t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt Sign.image t (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r ((ys.map fun y => (x, y)).filter (newI st)) (n + 1 - 1) j1)
          (10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 13800 * (j + 1) - 10 - κ) fun t' r' κ' m' => YPost U F EB P x st (y :: ys) (n + 1) j s t' r' (10 + (κ + κ')) (1 + m') :=
      fun t κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru' r hr]
      have mst : MemEqOutside (offR F (UB + 32)) s t := fun z hz => (mt z hz).trans (mu z)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ys) := by rw [rt _ (by decide), u8, h.ch.1]
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := yF_run t (pt'.trans u1) n (hd1 ys) (by omega) hdl t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR F (UB + 32)) s w := fun z hz => (mw z).trans (mst z hz)
      have ocw : OC U (UB + 32) w := oct.same fun q _ => rw' q
      refine Amt.mono (Q := fun t' r' κ' m' => YPost U F EB P x st (y :: ys) (n + 1) j s t' r' (10 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 10 * oldN st (ys.map fun y => (x, y)) + 60 * n + 1 + 13800 * (j1 + 1)) sw hkw hkw ?_) (bud3 hj1 hκ) (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw, msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      by_cases e : ys = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, List.filter_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, ocw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, hj1, by omega⟩
      · rw [if_neg (by rwa [h0])] at pw
        have hl := h.next g hy rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (row_run g hx hst hq ys n j1 w e pw hl (fun z hz => hy z (by simp [hz])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := YPost.next (y := y) (m1 := 1) (e := 0) (n := n + 1) (κ1 := 10 + κ + 2) rsw msw (by rw [List.map_cons, e1, Nat.zero_add]) rfl hj1 (by omega) h'
        rwa [show 10 + (κ + (2 + κ')) = 10 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 10) (K := 10 * oldN st (ys.map fun y => (x, y)) + 60 * (n + 1) + 1 + 13800 * (j + 1) - 10) su hku hku (Amt.bind one (by omega) ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, rt, mt, H⟩
    cases hd : decodeHWotsTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hd j
      rw [a1, a2, a3]
      exact hfin t κ j rt mt le_rfl (by omega) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hd j
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru' r hr]
      have mst : MemEqOutside (offR F (UB + 32)) s t := fun z hz => (mt z hz).trans (mu z)
      rw [a1]
      by_cases ok : skipOK U.y ds = true
      · simp only [if_pos ok] at H ⊢
        exact Amt.pure ⟨rst, mst, H.1, by omega, by omega, ⟨y, by simp, rfl, ni, by rw [rt _ (by decide), u21], H.2.2.2⟩, ds, hd, ok, H.2.1⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          exact Amt.pure ⟨rst, mst, H, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          exact hfin t κ (j - 1) rt mt (by omega) (by omega) H.1 H.2.1 H.2.2.1 H.2.2.2


end Alias29.Images.FieldTree.Sr.UO

