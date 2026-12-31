import Alias29JointAccept
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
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

abbrev u1P (i : Nat) : Word := Sign.PC_CODE_u1_offers + BitVec.ofNat 64 (4 * i)
abbrev u1C (i n : Nat) : List (BitVec 32) := (CODE_u1_offers.drop i).take n
abbrev uhP (i : Nat) : Word := Sign.PC_CODE_u_hit + BitVec.ofNat 64 (4 * i)
abbrev uhC (i n : Nat) : List (BitVec 32) := (CODE_u_hit.drop i).take n

theorem u1_steps (i n : Nat) {r : Result} (h : symRun {} (u1C i n) (u1P i) 60 = some r) (hin : i + n ≤ CODE_u1_offers.length) (s : MachineState)
    (hpc : s.pc = u1P i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub Sections.sign_CODE_u1_offers_at i n hin) s hpc ho
theorem uh_steps (i n : Nat) {r : Result} (h : symRun {} (uhC i n) (uhP i) 60 = some r) (hin : i + n ≤ CODE_u_hit.length) (s : MachineState)
    (hpc : s.pc = uhP i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub Sections.sign_CODE_u_hit_at i n hin) s hpc ho

abbrev pA.res : Result := eval% ((symRun {} (u1C 0 10) (u1P 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pA : (symRun {} (u1C 0 10) (u1P 0) 60) = some pA.res := Eq.refl (some pA.res)
#print axioms pA
abbrev pB.res : Result := eval% ((symRun {} (u1C 10 4) (u1P 10) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pB : (symRun {} (u1C 10 4) (u1P 10) 60) = some pB.res := Eq.refl (some pB.res)
#print axioms pB
abbrev pC.res : Result := eval% ((symRun {} (u1C 14 1) (u1P 14) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pC : (symRun {} (u1C 14 1) (u1P 14) 60) = some pC.res := Eq.refl (some pC.res)
#print axioms pC
abbrev pD.res : Result := eval% ((symRun {} (u1C 15 2) (u1P 15) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pD : (symRun {} (u1C 15 2) (u1P 15) 60) = some pD.res := Eq.refl (some pD.res)
#print axioms pD
abbrev pE.res : Result := eval% ((symRun {} (u1C 17 2) (u1P 17) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pE : (symRun {} (u1C 17 2) (u1P 17) 60) = some pE.res := Eq.refl (some pE.res)
#print axioms pE
abbrev pF.res : Result := eval% ((symRun {} (u1C 19 4) (u1P 19) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pF : (symRun {} (u1C 19 4) (u1P 19) 60) = some pF.res := Eq.refl (some pF.res)
#print axioms pF
abbrev pG.res : Result := eval% ((symRun {} (u1C 23 2) (u1P 23) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pG : (symRun {} (u1C 23 2) (u1P 23) 60) = some pG.res := Eq.refl (some pG.res)
#print axioms pG
abbrev pH.res : Result := eval% ((symRun {} (u1C 25 3) (u1P 25) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pH : (symRun {} (u1C 25 3) (u1P 25) 60) = some pH.res := Eq.refl (some pH.res)
#print axioms pH
abbrev lA.res : Result := eval% ((symRun {} (u1C 28 6) (u1P 28) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lA : (symRun {} (u1C 28 6) (u1P 28) 60) = some lA.res := Eq.refl (some lA.res)
#print axioms lA
abbrev lB.res : Result := eval% ((symRun {} (u1C 34 1) (u1P 34) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lB : (symRun {} (u1C 34 1) (u1P 34) 60) = some lB.res := Eq.refl (some lB.res)
#print axioms lB
abbrev lC.res : Result := eval% ((symRun {} (u1C 35 1) (u1P 35) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem lC : (symRun {} (u1C 35 1) (u1P 35) 60) = some lC.res := Eq.refl (some lC.res)
#print axioms lC
abbrev eA.res : Result := eval% ((symRun {} (u1C 36 2) (u1P 36) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem eA : (symRun {} (u1C 36 2) (u1P 36) 60) = some eA.res := Eq.refl (some eA.res)
#print axioms eA
abbrev eB.res : Result := eval% ((symRun {} (u1C 38 5) (u1P 38) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem eB : (symRun {} (u1C 38 5) (u1P 38) 60) = some eB.res := Eq.refl (some eB.res)
#print axioms eB
abbrev hA.res : Result := eval% ((symRun {} (uhC 0 8) (uhP 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hA : (symRun {} (uhC 0 8) (uhP 0) 60) = some hA.res := Eq.refl (some hA.res)
#print axioms hA
abbrev hB.res : Result := eval% ((symRun {} (uhC 8 3) (uhP 8) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hB : (symRun {} (uhC 8 3) (uhP 8) 60) = some hB.res := Eq.refl (some hB.res)
#print axioms hB
abbrev hC.res : Result := eval% ((symRun {} (uhC 11 2) (uhP 11) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hC : (symRun {} (uhC 11 2) (uhP 11) 60) = some hC.res := Eq.refl (some hC.res)
#print axioms hC
abbrev hD.res : Result := eval% ((symRun {} (uhC 13 1) (uhP 13) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hD : (symRun {} (uhC 13 1) (uhP 13) 60) = some hD.res := Eq.refl (some hD.res)
#print axioms hD
abbrev hE.res : Result := eval% ((symRun {} (uhC 14 2) (uhP 14) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hE : (symRun {} (uhC 14 2) (uhP 14) 60) = some hE.res := Eq.refl (some hE.res)
#print axioms hE
abbrev hQ.res : Result := eval% ((symRun {} (uhC 16 4) (uhP 16) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hQ : (symRun {} (uhC 16 4) (uhP 16) 60) = some hQ.res := Eq.refl (some hQ.res)
#print axioms hQ
abbrev hG.res : Result := eval% ((symRun {} (uhC 20 1) (uhP 20) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem hG : (symRun {} (uhC 20 1) (uhP 20) 60) = some hG.res := Eq.refl (some hG.res)
#print axioms hG
/-! ### The loop -/

/-- The loop needs no more than this. `EB`: entries of the partners, `N` of them with the values `P`; `pt`: place for the partner, `v`: the fixed value. -/
structure LP (U : Up) (F pt EB N : Nat) (P : Nat → Node) (v : Node) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U pt s
  sp : s.getReg .x2 = BitVec.ofNat 64 F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s EB ps
  fx : Val s (fixA pt) v
  pt : ub s 136 = BitVec.ofNat 64 pt
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  vs : ∀ x < N, Val s (EB + 24 * x) (P x)

/-- Addresses. -/
structure GP (U : Up) (F pt EB N : Nat) : Prop where
  up : UpOK U
  pt : pt = UB + 16 ∨ pt = UB + 32
  F8 : F % 8 = 0
  F2 : F + 144 ≤ U.m
  F1 : MS_TAB_END + 48 ≤ F
  E8 : EB % 8 = 0
  E1 : 0x110000 ≤ EB
  E2 : EB + 24 * N ≤ MS_TAB_END
  N1 : N < 2 ^ 16

def luClob : List Reg := .x8 :: .x21 :: offClob

/-- `lhu` at byte 4 of an aligned dword: bits 32 to 47. -/
theorem lhu2 (w : Word) : (extractHalfword w 2).zeroExtend 64 = (w <<< 16) >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp [extractHalfword, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem lA_run (s : MachineState) (hpc : s.pc = u1P 28) (EB x : Nat) (h9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 EB) (h0 : s.getReg .x8 = BitVec.ofNat 64 (x + 1))
    (h8 : EB % 8 = 0) (hE : EB + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps Sign.image s 6 6 t ∧ t.pc = Sign.PC_CODE_u_offer ∧ t.getReg .x1 = u1P 34 ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x) ∧
      t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x) ∧ RegsPreserved [.x1, .x7, .x8, .x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : (s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 = BitVec.ofNat 64 (EB + 24 * x) := by
    rw [h0, t24, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h9, ← BitVec.ofNat_add, Nat.add_comm]
  have e16 : BitVec.ofNat 64 (EB + 24 * x) + 16#64 = BitVec.ofNat 64 (EB + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, u1_steps 28 6 lA (by decide) s hpc ?_, by simp only [Result.toState_pc, lA.res, E.eval] <;> decide, by simp only [Result.toState_getReg, lA.res, RegFile.get, E.eval] <;> decide, e, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have v2 : accessValid ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 20#64) 2 = true := by
      have hm : MEMORY_BYTES = 2 ^ 24 := rfl
      rw [e, show BitVec.ofNat 64 (EB + 24 * x) + 20#64 = BitVec.ofNat 64 (EB + 24 * x + 20) from (BitVec.ofNat_add ..).symm]
      exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have al : ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25).toNat % 8 = 0 := by rw [e, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, v2⟩
  · change (extractHalfword (s.getMem ((s.getReg .x8 <<< 1 + s.getReg .x8) <<< 3 + s.getReg .x25 + 16#64)) 2).zeroExtend 64 = _
    rw [lhu2, e, e16, fld32]; rfl

/-- The two tests after an offer. -/
theorem lB_run (s : MachineState) (hpc : s.pc = u1P 34) (n q : Nat) (hn : n < 2 ^ 64) (hq : q < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 n) (h8 : s.getReg .x8 = BitVec.ofNat 64 q) :
    ∃ t k, k ≤ 2 ∧ Steps Sign.image s k k t ∧ t.pc = (if n = 0 then ufP else if q = 0 then u1P 36 else u1P 28) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have sB : Steps Sign.image s 1 1 _ := u1_steps 34 1 lB (by decide) s hpc (by simp [Result.obligs, lB.res, Oblig.all])
  have pB : (lB.res.toState s).pc = if n = 0 then ufP else u1P 35 := by
    simp only [Result.toState_pc, lB.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
    by_cases c : n = 0
    · rw [if_pos c, if_pos (by rw [c])] <;> decide
    · rw [if_neg c, if_neg (ofN_ne hn (by decide) c)] <;> decide
  have rB : ∀ r, (lB.res.toState s).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have mB : ∀ a, (lB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize lB.res.toState s = u at *
  by_cases c : n = 0
  · exact ⟨u, 1, by decide, sB, by rw [pB, if_pos c, if_pos c], rB, mB⟩
  rw [if_neg c] at pB
  have sC : Steps Sign.image u 1 1 _ := u1_steps 35 1 lC (by decide) u pB (by simp [Result.obligs, lC.res, Oblig.all])
  refine ⟨_, 2, le_rfl, sB.trans sC, ?_, fun r => (SymState.regsPreserved (clob := []) rfl u _ r (by simp)).trans (rB r), fun a => (SymState.memEq_of_nil rfl u _ a).trans (mB a)⟩
  simp only [Result.toState_pc, lC.res, E.eval, CmpOp.eval, rB, h8, bne_iff_ne, if_neg c]
  by_cases d : q = 0
  · rw [if_pos d, if_neg (by rw [d]; exact fun h => h rfl)] <;> decide
  · rw [if_neg d, if_pos (ofN_ne hq (by decide) d)] <;> decide

/-- What one round does not touch. -/
theorem lp_out {U : Up} {F pt EB N : Nat} (g : GP U F pt EB N) {s t : MachineState} (hm : MemEqOutside (offR F pt) s t) (a : Nat)
    (ha : UB + 128 ≤ a ∧ a < F - 48 ∨ fixA pt ≤ a ∧ a < fixA pt + 16) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.F2; have h2 := roLo; have h3 := g.up.m; have h4 := g.up.y; have h5 := g.F1; have h6 := tabE
  have hfa : fixA pt = UB + 16 ∧ pt = UB + 32 ∨ fixA pt = UB + 32 ∧ pt = UB + 16 := by
    rcases g.pt with h | h <;> rw [h]
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine hm _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem chain_hd {ps : List Nat} (h : ∀ x ∈ ps, x < 2 ^ 16) : hd1 ps ≤ 2 ^ 16 := by
  cases ps with
  | nil => simp [hd1]
  | cons x l => have := h x (by simp); simp only [hd1]; omega

variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}

/-- After `lA_run` and one offer, the loop state for the rest. -/
theorem LP.next (g : GP U F pt EB N) {x : Nat} {ps : List Nat} {n j n' j' : Nat} {s t : MachineState} (h : LP U F pt EB N P v (x :: ps) n j s) (hx : ∀ y ∈ x :: ps, y < N)
    (hr : RegsPreserved luClob s t) (h8 : t.getReg .x8 = BitVec.ofNat 64 (fld 32 s EB x)) (hm : MemEqOutside (offR F pt) s t) (oc : OC U pt t) (hn : t.getReg .x26 = BitVec.ofNat 64 n')
    (hj : ub t 120 = BitVec.ofNat 64 j') : LP U F pt EB N P v ps n' j' t := by
  have hB : UB = 0x4900 := rfl
  have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2
  have o := lp_out g hm
  refine ⟨h.fix.frame g.up g.pt g.F1 g.F2 hm, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, by rw [h8, h.ch.1],
    Chain.frameZ (n := N) (fun y hy => o _ (by omega)) ps (fun y hy => hx y (by simp [hy])) h.ch.2, ⟨(o _ (by omega)).trans h.fx.1, (o _ (by omega)).trans h.fx.2.1, h.fx.2.2⟩,
    (o (UB + 136) (by have := tabE; omega)).trans h.pt, hn, hj, fun y hy => ⟨(o _ (by omega)).trans (h.vs y hy).1, (o _ (by omega)).trans (h.vs y hy).2.1, (h.vs y hy).2.2⟩⟩

/-- End of the loop. -/
def LPost (U : Up) (F pt EB : Nat) (f : Nat → Nat × Nat) (ps : List Nat) (n j : Nat) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved luClob s t ∧ MemEqOutside (offR F pt) s t ∧
  match r with
  | .inr (n', j') => t.pc = u1P 36 ∧ t.getReg .x26 = BitVec.ofNat 64 n' ∧ ub t 120 = BitVec.ofNat 64 j' ∧ 1 ≤ n' ∧ n' + m = n ∧ m = ps.length ∧ j' ≤ j ∧ κ ≤ 58 * m + 13800 * (j - j')
  | .inl none => t.pc = ufP ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = Sign.PC_CODE_u_hit ∧ m ≤ n ∧ κ ≤ 58 * m + 13800 * (j + 1) ∧ (∃ x ∈ ps, p = f x ∧ t.getReg .x21 = BitVec.ofNat 64 (EB + 24 * x)) ∧
      ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

theorem LPost.next {f : Nat → Nat × Nat} {x : Nat} {ps : List Nat} {n j j1 : Nat} {s s1 t : MachineState} {r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)} {κ κ1 m : Nat}
    (hr : RegsPreserved luClob s s1) (hm : MemEqOutside (offR F pt) s s1) (hj : j1 ≤ j) (hκ : κ1 ≤ 58 + 13800 * (j - j1)) (h : LPost U F pt EB f ps n j1 s1 t r κ m) :
    LPost U F pt EB f (x :: ps) (n + 1) j s t r (κ1 + κ) (1 + m) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨hr.trans a1 (fun _ h => h) (fun _ h => h), fun y hy => (a2 y hy).trans (hm y hy), ?_⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · obtain ⟨b1, b2, b3⟩ := a3; exact ⟨b1, by omega, by omega⟩
  · obtain ⟨b1, b2, b3, ⟨y, b4, b5⟩, b6⟩ := a3; exact ⟨b1, by omega, by omega, ⟨y, by simp [b4], b5⟩, b6⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a3; exact ⟨b1, b2, b3, b4, by omega, by simp; omega, by omega, by omega⟩

theorem bud {L j j1 κ : Nat} (h : j1 ≤ j) (hκ : κ ≤ 48 + 13800 * (j - j1)) : 2 + (58 * L + 13800 * (j1 + 1)) ≤ 58 * (L + 1) + 13800 * (j + 1) - 8 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega

theorem loop_run (g : GP U F pt EB N) {c : Ctx} {k : Nat} {l r : PSt} {f : Nat → Nat × Nat} (hq : ∀ x < N, c.ask k 0 0 (l.at' (f x).1) (r.at' (f x).2) = msgQ U pt v (P x)) :
    ∀ (ps : List Nat) (n j : Nat) (s : MachineState), ps ≠ [] → s.pc = u1P 28 → LP U F pt EB N P v ps n j s → (∀ x ∈ ps, x < N) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt Sign.image s (offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) n j) (58 * ps.length + 13800 * (j + 1)) (LPost U F pt EB f ps n j s)
  | [], _, _, _, h, _, _, _, _, _, _ => absurd rfl h
  | x :: ps, 0, _, _, _, _, _, _, h, _, _ => by omega
  | x :: ps, n + 1, j, s, _, hpc, h, hx, _, hn, hj => by
    have g1 := g.E1; have g2 := g.E2; have g3 := g.F1; have g4 := g.F2; have g5 := g.E8; have g6 := g.N1
    have hM := roLo; have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have x1 := hx x (by simp)
    obtain ⟨u, su, pu, u1, u21, u8, ru, mu⟩ := lA_run s hpc EB x h.s9 h.s0 (by omega) (by omega)
    have mu' : MemEqOutside (offR F pt) s u := fun a _ => mu a
    have oc := h.oc
    have k1 : ∀ r, r ∉ [Reg.x1, .x7, .x8, .x21] → u.getReg r = s.getReg r := ru
    have ocu : OC U pt u := ⟨(k1 _ (by decide)).trans oc.t0, (k1 _ (by decide)).trans oc.a0, (k1 _ (by decide)).trans oc.a1, (k1 _ (by decide)).trans oc.a2, (k1 _ (by decide)).trans oc.a3,
      (k1 _ (by decide)).trans oc.a4, (k1 _ (by decide)).trans oc.a5, (k1 _ (by decide)).trans oc.a6, (k1 _ (by decide)).trans oc.a7, (k1 _ (by decide)).trans oc.s1,
      (k1 _ (by decide)).trans oc.s7, (k1 _ (by decide)).trans oc.s11⟩
    have one := oneSpec_SG u U F pt (EB + 24 * x) n j v (P x) pu g.up (h.fix.frame g.up g.pt g.F1 g.F2 mu') ocu g.pt ((mu _).trans h.pt) ((k1 _ (by decide)).trans h.sp) g.F8 g.F1 g.F2
      (by rw [u1]; decide) u21 (by omega) (by omega) (by omega) ⟨(mu _).trans (h.vs x x1).1, (mu _).trans (h.vs x x1).2.1, (h.vs x x1).2.2⟩ ⟨(mu _).trans h.fx.1, (mu _).trans h.fx.2.1, h.fx.2.2⟩
      ((k1 _ (by decide)).trans h.n) (by omega) ((mu _).trans h.j) hj
    have hc1 : cW1 = 13800 := rfl
    simp only [List.map_cons, offP, hq x x1]
    have hfin : ∀ (t : MachineState) (a : BitVec 256) (κ j1 : Nat), RegsPreserved offClob u t → MemEqOutside (offR F pt) u t → j1 ≤ j → κ ≤ 48 + 13800 * (j - j1) →
        t.pc = u.getReg .x1 → OC U pt t → t.getReg .x26 = BitVec.ofNat 64 n → ub t 120 = BitVec.ofNat 64 j1 →
        Amt Sign.image t (if (n + 1 == 1) = true then pure (.inl none) else offP c (accU (skipOK U.y) U.y U.cr) k l r (ps.map f) (n + 1 - 1) j1)
          (58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ) fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m') := fun t a κ j1 rt mt hj1 hκ pt' oct t26 tj => by
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      have t8 : t.getReg .x8 = BitVec.ofNat 64 (hd1 ps) := by rw [rt _ (by decide), u8, h.ch.1]
      have hps : ∀ y ∈ ps, y < 2 ^ 16 := fun y hy => (hx y (by simp [hy])).trans g6
      obtain ⟨w, kw, hkw, sw, pw, rw', mw⟩ := lB_run t (pt'.trans u1) n (hd1 ps) (by omega) (lt_of_le_of_lt (chain_hd hps) (by decide)) t26 t8
      have rsw : RegsPreserved luClob s w := fun r hr => (rw' r).trans (rst r hr)
      have msw : MemEqOutside (offR F pt) s w := fun y hy => (mw y).trans (mst y hy)
      have hb : 2 + (58 * ps.length + 13800 * (j1 + 1)) ≤ 58 * (ps.length + 1) + 13800 * (j + 1) - 8 - κ := bud hj1 hκ
      refine Amt.mono (Q := fun t' r' κ' m' => LPost U F pt EB f (x :: ps) (n + 1) j s t' r' (8 + (κ + κ')) (1 + m'))
        (Amt.steps (k1 := 2) (K := 58 * ps.length + 13800 * (j1 + 1)) sw hkw hkw ?_) hb (fun _ _ _ _ _ h => h)
      by_cases n0 : n = 0
      · rw [if_pos n0] at pw
        rw [if_pos (by simp [n0])]
        exact Amt.pure ⟨rsw, msw, pw, by omega, by omega⟩
      rw [if_neg n0] at pw
      rw [if_neg (by simp [n0]), Nat.add_sub_cancel]
      have ocw : OC U pt w := ⟨(rw' _).trans oct.t0, (rw' _).trans oct.a0, (rw' _).trans oct.a1, (rw' _).trans oct.a2, (rw' _).trans oct.a3, (rw' _).trans oct.a4, (rw' _).trans oct.a5, (rw' _).trans oct.a6,
        (rw' _).trans oct.a7, (rw' _).trans oct.s1, (rw' _).trans oct.s7, (rw' _).trans oct.s11⟩
      by_cases e : ps = []
      · subst e
        rw [if_pos (by rfl)] at pw
        simp only [List.map_nil, offP]
        exact Amt.pure ⟨rsw, msw, pw, (rw' _).trans t26, (mw _).trans tj, by omega, by omega, by simp, hj1, by omega⟩
      · rw [if_neg (by cases ps with | nil => exact absurd rfl e | cons y l => simp [hd1])] at pw
        have hl := h.next g hx rsw (by rw [rw', rt _ (by decide), u8]) msw ocw ((rw' _).trans t26) ((mw _).trans tj)
        refine (loop_run g hq ps n j1 w e pw hl (fun y hy => hx y (by simp [hy])) (by omega) (by omega) (by omega)).mono le_rfl fun t' r' κ' m' _ h' => ?_
        have := LPost.next (x := x) (κ1 := 8 + κ + 2) rsw msw hj1 (by omega) h'
        rwa [show 8 + (κ + (2 + κ')) = 8 + κ + 2 + κ' by omega]
    refine (Amt.steps (k1 := 8) (K := 58 * (ps.length + 1) + 13800 * (j + 1) - 8) su (by decide) (by decide) (Amt.bind one (by omega) ?_)).mono (by simp only [List.length_cons]; omega) (fun _ _ _ _ _ h => h)
    rintro t a κ m hκ ⟨rfl, rt, mt, H⟩
    cases hd : decodeHWotsTarget U.y U.cr a with
    | none =>
      rw [hd] at H
      obtain ⟨a1, a2, a3⟩ := accU_none (ok := skipOK U.y) hd j
      rw [a1, a2, a3]
      exact hfin t a κ j rt mt le_rfl (by omega) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    | some ds =>
      rw [hd] at H
      obtain ⟨a1, a2⟩ := accU_some (ok := skipOK U.y) hd j
      have rst : RegsPreserved luClob s t := fun r hr => by rw [rt r (fun h => hr (by simp [luClob, h])), ru.mono (c₂ := luClob) (by decide) r hr]
      have mst : MemEqOutside (offR F pt) s t := fun y hy => (mt y hy).trans (mu y)
      rw [a1]
      by_cases ok : skipOK U.y ds = true
      · simp only [if_pos ok] at H ⊢
        exact Amt.pure ⟨rst, mst, H.1, by omega, by omega, ⟨x, by simp, rfl, by rw [rt _ (by decide), u21]⟩, ds, hd, ok, H.2.1⟩
      · obtain ⟨a3, a4⟩ := a2 (by simpa using ok)
        rw [a3, a4, if_neg ok]
        simp only [if_neg ok] at H
        by_cases j0 : j = 0
        · rw [if_pos j0] at H
          rw [if_pos (by simp [j0])]
          exact Amt.pure ⟨rst, mst, H, by omega, by omega⟩
        · rw [if_neg j0] at H
          rw [show (j == 0) = false by simpa using j0, Bool.false_or]
          exact hfin t a κ (j - 1) rt mt (by omega) (by omega) H.1 H.2.1 H.2.2.1 H.2.2.2


end Alias29.Images.FieldTree.Sr.UO

