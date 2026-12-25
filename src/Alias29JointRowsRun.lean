import Alias29JointRow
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
variable {U : Up} {F EB N x A B : Nat} {P : Nat → Node} {v : Node}
/-! ### Start and end of a row -/

theorem hd1_lt16 {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : hd1 L < 2 ^ 16 := by
  cases L with
  | nil => decide
  | cons x L => have := h x (List.mem_cons_self ..); simp only [hd1]; omega
/-- First index of a bucket. -/
theorem lo32u {L : List Nat} {n : Nat} (h : ∀ x ∈ L, x < n) (hn : n < 2 ^ 16) : (BitVec.ofNat 64 (hd1 L + 2 ^ 32 * hd1 L.reverse) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 L) := by
  have h1 := hd1_lt16 h hn
  have h2 := hd1_lt16 (L := L.reverse) (fun x hx => h x (List.mem_reverse.1 hx)) hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
theorem hd1_nil {L : List Nat} : hd1 L = 0 ↔ L = [] := by cases L <;> simp [hd1]

/-- Address of entry `x`, from the base minus 24. -/
theorem ent_adr {w : Word} {E x : Nat} (h : w + 24#64 = BitVec.ofNat 64 E) : (BitVec.ofNat 64 (x + 1) <<< 1 + BitVec.ofNat 64 (x + 1)) <<< 3 + w = BitVec.ofNat 64 (E + 24 * x) := by
  rw [t24, show 24 * (x + 1) = 24 * x + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 24), show BitVec.ofNat 64 24 = 24#64 from rfl, h, ← BitVec.ofNat_add, Nat.add_comm]

theorem x0_run (s : MachineState) (hpc : s.pc = u2P 28) (q : Nat) (hq : q < 2 ^ 64) (h : s.getReg .x18 = BitVec.ofNat 64 q) :
    ∃ t, Steps Sign.image s 1 1 t ∧ t.pc = (if q = 0 then ufP else u2P 29) ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, u2_steps 28 1 xA (by decide) s hpc (by simp [Result.obligs, xA.res, Oblig.all]), ?_, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, xA.res, E.eval, CmpOp.eval, h, beq_iff_eq]
  by_cases c : q = 0
  · rw [if_pos c, if_pos (by rw [c])] <;> decide
  · rw [if_neg c, if_neg (ofN_ne hq (by decide) c)] <;> decide

/-- The left entry `x` to the message block, and the first partner. `Y`: its bucket on the right. -/
theorem x_run (s : MachineState) (hpc : s.pc = u2P 29) (EL BU x β M : Nat) (w : Node) (Y : List Nat) (h2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB)
    (w1 : ub s 152 + 24#64 = BitVec.ofNat 64 EL) (w2 : ub s 160 = BitVec.ofNat 64 (2 ^ β - 1)) (w3 : ub s 168 = BitVec.ofNat 64 BU) (hv : Val s (EL + 24 * x) w) (hβ : β ≤ 20)
    (hE : EL % 8 = 0 ∧ UB + 184 ≤ EL ∧ EL + 24 * x + 24 ≤ 2 ^ 24) (hU : BU % 8 = 0 ∧ UB + 184 ≤ BU ∧ BU + 8 * 2 ^ β ≤ 2 ^ 24)
    (hb : s.getMem (BitVec.ofNat 64 (BU + 8 * (w.toNat % 2 ^ β))) = BitVec.ofNat 64 (hd1 Y + 2 ^ 32 * hd1 Y.reverse)) (hY : ∀ y ∈ Y, y < M) (hM : M < 2 ^ 16) :
    ∃ t, Steps Sign.image s 18 18 t ∧ t.pc = (if Y = [] then u2P 60 else u2P 47) ∧ t.getReg .x8 = BitVec.ofNat 64 (hd1 Y) ∧ RegsPreserved [.x6, .x7, .x8, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 x else if a = BitVec.ofNat 64 (UB + 24) then nodeLo1 w else if a = BitVec.ofNat 64 (UB + 16) then nodeLo0 w else s.getMem a := by
  have hB' : UB = 0x4900 := rfl
  have e1 : (s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) = BitVec.ofNat 64 (EL + 24 * x) := by rw [h2, h27, ubA]; exact ent_adr w1
  have e8 : BitVec.ofNat 64 (EL + 24 * x) + 8#64 = BitVec.ofNat 64 (EL + 24 * x + 8) := (BitVec.ofNat_add ..).symm
  have sB : Steps Sign.image s 7 7 _ := u2_steps 29 7 xB (by decide) s hpc (by
    have a0 : accessValid (s.getReg .x27 + 152#64) 8 = true := by rw [h27]; decide
    have a1 : accessValid ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) + 0#64) 8 = true := by rw [e1, BitVec.add_zero]; exact av (by omega) (by omega)
    have a2 : accessValid ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) + 8#64) 8 = true := by rw [e1, e8]; exact av (by omega) (by omega)
    exact ⟨a2, a1, a0⟩)
  have bP : (xB.res.toState s).pc = u2P 36 := by simp only [Result.toState_pc, xB.res, E.eval] <;> decide
  have b7 : (xB.res.toState s).getReg .x7 = nodeLo0 w := by
    change s.getMem ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64)) = _; rw [e1]; exact hv.1
  have b28 : (xB.res.toState s).getReg .x28 = nodeLo1 w := by
    change s.getMem ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) + 8#64) = _; rw [e1, e8]; exact hv.2.1
  have bR : RegsPreserved [.x6, .x7, .x28] s (xB.res.toState s) := SymState.regsPreserved rfl s _
  have bM : ∀ a, (xB.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize xB.res.toState s = u at *
  have u27 := (bR .x27 (by decide)).trans h27
  have u18 := (bR .x18 (by decide)).trans h2
  have sC : Steps Sign.image u 4 4 _ := u2_steps 36 4 xC (by decide) u bP (by simp only [Result.obligs, xC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u27]; decide)
  have cP : (xC.res.toState u).pc = u2P 40 := by simp only [Result.toState_pc, xC.res, E.eval] <;> decide
  have cR : RegsPreserved [.x28] u (xC.res.toState u) := SymState.regsPreserved rfl u _
  have cM : ∀ a, (xC.res.toState u).getMem a = if a = BitVec.ofNat 64 (UB + 128) then BitVec.ofNat 64 x else if a = BitVec.ofNat 64 (UB + 24) then nodeLo1 w else if a = BitVec.ofNat 64 (UB + 16) then nodeLo0 w else s.getMem a := fun a => by
    rw [← ubA, ← ubA, ← ubA, ← u27, ← b7, ← b28, ← ofN_dec (n := x), ← u18, ← bM a]; rfl
  generalize xC.res.toState u = v at *
  have v27 := (cR .x27 (by decide)).trans u27
  have v7 := (cR .x7 (by decide)).trans b7
  have k : ∀ y, y < 2 ^ 64 → UB + 136 ≤ y → v.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [cM, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega))]
  have m1 : v.getMem (v.getReg .x27 + 160#64) = BitVec.ofNat 64 (2 ^ β - 1) := by rw [v27, ubA, k _ (by omega) (by omega)]; exact w2
  have m2 : v.getMem (v.getReg .x27 + 168#64) = BitVec.ofNat 64 BU := by rw [v27, ubA, k _ (by omega) (by omega)]; exact w3
  have z1 : w.toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have e2 : (v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64) = BitVec.ofNat 64 (BU + 8 * (w.toNat % 2 ^ β)) := by
    rw [v7, m1, m2, bucket_no _ hβ, ← BitVec.ofNat_add, Nat.add_comm]
  have d8 : (xD.res.toState v).getReg .x8 = BitVec.ofNat 64 (hd1 Y) := by
    change (extractWord32 (v.getMem ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64))) 0).zeroExtend 64 = _
    rw [lwu0, e2, k _ (by omega) (by omega), hb, lo32u hY hM]
  refine ⟨_, (sB.trans sC).trans (u2_steps 40 7 xD (by decide) v cP ?_), ?_, d8, fun r hr => ?_, fun a => (SymState.memEq_of_nil rfl v _ a).trans (cM a)⟩
  · have a0 : accessValid (v.getReg .x27 + 160#64) 8 = true := by rw [v27]; decide
    have a1 : accessValid (v.getReg .x27 + 168#64) 8 = true := by rw [v27]; decide
    have a2 : accessValid ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64) + 0#64) 4 = true := by rw [e2, BitVec.add_zero]; exact av4 (by omega) (by omega)
    have al : ((v.getReg .x7 &&& v.getMem (v.getReg .x27 + 160#64)) <<< 3 + v.getMem (v.getReg .x27 + 168#64)).toNat % 8 = 0 := by rw [e2, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, a2, a1, a0⟩
  · have : (xD.res.toState v).pc = if ((xD.res.toState v).getReg .x8 == 0#64) = true then u2P 60 else u2P 47 := congrArg₂ (ite _) (by simp only [E.eval] <;> decide) (by simp only [E.eval] <;> decide)
    rw [this, d8]
    refine if_congr ?_ rfl rfl
    rw [beq_iff_eq, ← hd1_nil]
    have hl := hd1_lt16 hY hM
    exact ⟨fun h => by_contra fun c => ofN_ne (by omega) (by decide) c h, fun h => by rw [h]⟩
  · refine (SymState.regsPreserved (clob := [.x6, .x7, .x8, .x28]) rfl v _ r hr).trans ?_
    rw [cR.mono (c₂ := [.x6, .x7, .x8, .x28]) (by decide) r hr, bR.mono (c₂ := [.x6, .x7, .x8, .x28]) (by decide) r hr]

/-- The next left entry. -/
theorem z_run (s : MachineState) (hpc : s.pc = u2P 60) (EL x : Nat) (h2 : s.getReg .x18 = BitVec.ofNat 64 (x + 1)) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (w1 : ub s 152 + 24#64 = BitVec.ofNat 64 EL)
    (hE : EL % 8 = 0 ∧ EL + 24 * x + 24 ≤ 2 ^ 24) : ∃ t, Steps Sign.image s 7 7 t ∧ t.pc = u2P 28 ∧ t.getReg .x18 = BitVec.ofNat 64 (fld 48 s EL x) ∧ RegsPreserved [.x6, .x7, .x18] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have e1 : (s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) = BitVec.ofNat 64 (EL + 24 * x) := by rw [h2, h27, ubA]; exact ent_adr w1
  have e16 : BitVec.ofNat 64 (EL + 24 * x) + 16#64 = BitVec.ofNat 64 (EL + 24 * x + 16) := (BitVec.ofNat_add ..).symm
  refine ⟨_, u2_steps 60 7 zA (by decide) s hpc ?_, by simp only [Result.toState_pc, zA.res, E.eval] <;> decide, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have a0 : accessValid (s.getReg .x27 + 152#64) 8 = true := by rw [h27]; decide
    have a1 : accessValid ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) + 22#64) 2 = true := by
      rw [e1, show BitVec.ofNat 64 (EL + 24 * x) + 22#64 = BitVec.ofNat 64 (EL + 24 * x + 16 + 6) from (BitVec.ofNat_add ..).symm]; exact av2 (by omega) (by omega)
    have al : ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64)).toNat % 8 = 0 := by rw [e1, bv_ofNat_toNat_of_lt (by omega)]; omega
    exact ⟨al, a1, a0⟩
  · change (extractHalfword (s.getMem ((s.getReg .x18 <<< 1 + s.getReg .x18) <<< 3 + s.getMem (s.getReg .x27 + 152#64) + 16#64)) 3).zeroExtend 64 = _
    rw [lhu3, e1, e16, fld48u]; rfl

/-! ### All rows -/

/-- Memory of the two loops. -/
def u2L (F : Nat) : List (Nat × Nat) := [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 120, UB + 136), (0x1260, 0x1310), (F - 48, F), (F + 136, F + 144)]

/-- Addresses and sizes of nodes 2 and 3. -/
structure N2 (T : Tab) (β : Nat) (l r : PSt) (ur : List Nat) : Prop where
  b20 : β ≤ 20
  el : T.eb 2 % 8 = 0 ∧ 0x190000 ≤ T.eb 2 ∧ T.eb 2 + 24 * l.es.length ≤ MS_TAB_END ∧ l.es.length < 2 ^ 16
  er : T.eb 3 % 8 = 0 ∧ 0x190000 ≤ T.eb 3 ∧ T.eb 3 + 24 * r.es.length ≤ MS_TAB_END ∧ r.es.length < 2 ^ 16
  ub : T.ub 3 % 8 = 0 ∧ 0x190000 ≤ T.ub 3 ∧ T.ub 3 + 8 * 2 ^ β ≤ MS_TAB_END
  ur : ∀ y ∈ ur, y < r.es.length

/-- At `u2_x`: the left entries `L` are left. -/
structure X2 (T : Tab) (U : Up) (β st : Nat) (l r : PSt) (ur L : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (UB + 32) s
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 (T.eb 3)
  s2 : s.getReg .x18 = BitVec.ofNat 64 (hd1 L)
  s8 : s.getReg .x24 = BitVec.ofNat 64 ((st + 1) / 2)
  s6 : s.getReg .x22 = BitVec.ofNat 64 (st / 2)
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  pt : ub s 136 = BitVec.ofNat 64 (UB + 32)
  w1 : ub s 152 + 24#64 = BitVec.ofNat 64 (T.eb 2)
  w2 : ub s 160 = BitVec.ofNat 64 (2 ^ β - 1)
  w3 : ub s 168 = BitVec.ofNat 64 (T.ub 3)
  chL : Chain 48 s (T.eb 2) L
  vl : ∀ x < l.es.length, Val s (T.eb 2 + 24 * x) (l.at' x)
  vr : ∀ y < r.es.length, Val s (T.eb 3 + 24 * y) (r.at' y)
  bk : Bkts 48 s (T.ub 3) (T.eb 3) β r.es ur

theorem u2L_out {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u2L T.F) s t) (a : Nat) (ha : UB + 136 ≤ a ∧ a < MS_TAB_END) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
theorem u2L_u1 {F : Nat} {s t : MachineState} (h : MemEqOutside (u2L F) s t) : MemEqOutside (u1R0 F) s t := fun x hx => h x (by
  simp only [u1R0, u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-- What no row changes. -/
theorem X2.move {T : Tab} {U : Up} (g : GU T U) {β st : Nat} {l r : PSt} {ur L L' : List Nat} {n j n' j' : Nat} (G : N2 T β l r ur) {s t : MachineState} (h : X2 T U β st l r ur L n j s)
    (hr : RegsPreserved (.x18 :: luClob) s t) (hm : MemEqOutside (u2L T.F) s t) (oc : OC U (UB + 32) t) (hn : t.getReg .x26 = BitVec.ofNat 64 n') (hj : ub t 120 = BitVec.ofNat 64 j')
    (h2 : t.getReg .x18 = BitVec.ofNat 64 (hd1 L')) (hc : Chain 48 s (T.eb 2) L') (hL : ∀ x ∈ L', x < l.es.length) : X2 T U β st l r ur L' n' j' t := by
  have hB : UB = 0x4900 := rfl
  have e1 := G.el; have e2 := G.er; have e3 := G.ub; have hE := tabE
  have o := u2L_out g hm
  have p := Nat.two_pow_pos β
  refine ⟨g.fix (u2L_u1 hm) h.fix, oc, (hr _ (by decide)).trans h.sp, by rw [hr _ (by decide)]; exact h.s9, h2, (hr _ (by decide)).trans h.s8, (hr _ (by decide)).trans h.s6, hn, hj,
    (o (UB + 136) (by omega)).trans h.pt, ?_, (o (UB + 160) (by omega)).trans h.w2, (o (UB + 168) (by omega)).trans h.w3, Chain.frameZ (n := l.es.length) (fun y hy => o _ (by omega)) L' hL hc,
    fun x hx => ⟨(o _ (by omega)).trans (h.vl x hx).1, (o _ (by omega)).trans (h.vl x hx).2.1, (h.vl x hx).2.2⟩, fun x hx => ⟨(o _ (by omega)).trans (h.vr x hx).1, (o _ (by omega)).trans (h.vr x hx).2.1, (h.vr x hx).2.2⟩,
    fun z hz => ⟨(o _ (by omega)).trans (h.bk z hz).1, Chain.frameZ (n := r.es.length) (fun y hy => o _ (by omega)) _ (fun y hy => G.ur y (List.mem_of_mem_filter hy)) (h.bk z hz).2⟩⟩
  rw [ub, o _ (by omega)]; exact h.w1

/-- The pairs of one left entry are its bucket on the right. -/
theorem pairs_row (β : Nat) (l r : PSt) (x : Nat) (L ur : List Nat) :
    pairsP β l r (x :: L) ur = (inB β r.es ur ((l.at' x).toNat % 2 ^ β)).map (fun y => (x, y)) ++ pairsP β l r L ur := by
  unfold pairsP inB
  rw [List.flatMap_cons]
  congr 2
  refine List.filter_congr fun y _ => ?_
  unfold agree PSt.at'
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm

/-- End of the two loops. -/
def XPost (T : Tab) (U : Up) (β st : Nat) (l r : PSt) (ur L : List Nat) (n j : Nat) (s t : MachineState) (y : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved (.x18 :: luClob) s t ∧ MemEqOutside (u2L T.F) s t ∧ m ≤ n ∧ κ ≤ 30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * m + 1 + 13800 * (j + 1) ∧
  match y with
  | .inl (some (p, a)) => t.pc = Sign.PC_CODE_u_hit ∧ p ∈ (pairsP β l r L ur).filter (newI st) ∧ p.2 < r.es.length ∧ t.getReg .x21 = BitVec.ofNat 64 (T.eb 3 + 24 * p.2) ∧ Val t (UB + 16) (l.at' p.1) ∧
      Val t (UB + 32) (r.at' p.2) ∧ ub t 128 = BitVec.ofNat 64 p.1 ∧ ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)
  | _ => t.pc = ufP

theorem bud4 {o1 o2 R n n' m j j1 κ : Nat} (h : j1 ≤ j) (hn : n' + m = n) (hκ : κ ≤ 10 * o1 + 60 * m + 1 + 13800 * (j - j1)) :
    8 + (30 * R + 10 * o2 + 60 * n' + 1 + 13800 * (j1 + 1)) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + 13800 * (j + 1) - 21 - κ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega
theorem bud5 {o1 o2 R n' m m' j j1 κ κ' : Nat} (h : j1 ≤ j) (hκ : κ ≤ 10 * o1 + 60 * m + 1 + 13800 * (j - j1)) (hκ' : κ' ≤ 30 * R + 10 * o2 + 60 * m' + 1 + 13800 * (j1 + 1)) :
    21 + (κ + (8 + κ')) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * (m + m') + 1 + 13800 * (j + 1) := by
  have := n'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left] at hκ
  have e : 13800 * (j1 + d + 1) = 13800 * (j1 + 1) + 13800 * d := by ring
  rw [e]
  generalize 13800 * (j1 + 1) = x at *
  generalize 13800 * d = y at *
  omega

theorem bud6 (R o1 o2 n J : Nat) : 10 * o1 + 60 * n + 1 + J ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J - 21 := by omega
theorem bud7 (R o1 o2 n J : Nat) : 21 + (30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J - 21) ≤ 30 * (R + 1) + 10 * (o1 + o2) + 60 * n + 1 + J := by omega

theorem rows_run {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {k β st : Nat} {l r : PSt} {ur : List Nat} (G : N2 T β l r ur) (hst : st < 2 ^ 17) (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) :
    ∀ (L : List Nat) (n j : Nat) (s : MachineState), s.pc = u2P 28 → X2 T U β st l r ur L n j s → (∀ x ∈ L, x < l.es.length) → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      Amt Sign.image s (offP c (accU (skipOK U.y) U.y U.cr) k l r ((pairsP β l r L ur).filter (newI st)) n j) (30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * n + 1 + 13800 * (j + 1))
        (XPost T U β st l r ur L n j s)
  | [], n, j, s, hpc, h, _, hn, _, _ => by
    obtain ⟨t, st', pt, rt, mt⟩ := x0_run s hpc 0 (by decide) h.s2
    rw [if_pos rfl] at pt
    simp only [pairsP, List.flatMap_nil, List.filter_nil, offP]
    refine Amt.mono (Q := XPost T U β st l r ur [] n j s) (Amt.steps (k1 := 1) (K := 0) st' le_rfl le_rfl (Amt.pure ?_)) (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨fun q _ => rt q, fun a _ => mt a, Nat.zero_le _, by omega, pt⟩
  | x :: L, n, j, s, hpc, h, hL, hn, hn', hj => by
    have hB : UB = 0x4900 := rfl
    have e1 := G.el; have e2 := G.er; have e3 := G.ub; have hE := tabE; have h1 := g.nums; have h2 := g.F; have h3 := g.F2
    have hTE : MS_TAB_END ≤ 2 ^ 24 := by decide
    have xl := hL x (by simp)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = inB β r.es ur ((l.at' x).toNat % 2 ^ β) := ⟨_, rfl⟩
    have Yl : ∀ y ∈ Y, y < r.es.length := fun y hy => G.ur y (by rw [hY] at hy; exact List.mem_of_mem_filter hy)
    have z1 : (l.at' x).toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
    have bk := h.bk _ z1
    rw [← hY] at bk
    have gp : GP U T.F (UB + 32) (T.eb 3) r.es.length := ⟨g.up, .inr rfl, h1.1, by omega, h2, e2.1, by omega, e2.2.2.1, e2.2.2.2⟩
    obtain ⟨s1, q1, p1, r1, m1⟩ := x0_run s hpc (x + 1) (by omega) h.s2
    rw [if_neg (by omega)] at p1
    obtain ⟨u, q2, pu, u8, ru, mu⟩ := x_run s1 p1 (T.eb 2) (T.ub 3) x β r.es.length (l.at' x) Y ((r1 _).trans h.s2) ((r1 _).trans h.oc.s11) (by rw [ub, m1]; exact h.w1) ((m1 _).trans h.w2) ((m1 _).trans h.w3)
      ⟨(m1 _).trans (h.vl x xl).1, (m1 _).trans (h.vl x xl).2.1, (h.vl x xl).2.2⟩ G.b20 (by omega) (by omega) ((m1 _).trans bk.1) Yl e2.2.2.2
    have rsu : RegsPreserved luClob s u := fun q hq => (ru.mono (c₂ := luClob) (by decide) q hq).trans (r1 q)
    have rsu' : ∀ q, q ∉ [Reg.x6, .x7, .x8, .x28] → u.getReg q = s.getReg q := fun q hq => (ru q hq).trans (r1 q)
    have msu : MemEqOutside (u2L T.F) s u := fun a ha => by
      simp only [u2L, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mu, if_neg, if_neg, if_neg, m1] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    have ku : ∀ y, y < 2 ^ 64 → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 136 ≤ y) → u.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
      rw [mu, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), m1]
    have ocu : OC U (UB + 32) u := h.oc.same fun q hq => rsu' q (by revert hq; cases q <;> decide)
    have u26 : u.getReg .x26 = BitVec.ofNat 64 n := (rsu' _ (by decide)).trans h.n
    have uj : ub u 120 = BitVec.ofNat 64 j := (ku _ (by omega) (by omega)).trans h.j
    have uv : Val u (UB + 16) (l.at' x) := ⟨by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl],
      by rw [mu, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl], (h.vl x xl).2.2⟩
    have u128 : ub u 128 = BitVec.ofNat 64 x := by rw [ub, mu, if_pos rfl]
    have u18 : u.getReg .x18 = BitVec.ofNat 64 (x + 1) := (rsu' _ (by decide)).trans h.s2
    have row : Amt Sign.image u (offP c (accU (skipOK U.y) U.y U.cr) k l r ((Y.map fun y => (x, y)).filter (newI st)) n j) (10 * oldN st (Y.map fun y => (x, y)) + 60 * n + 1 + 13800 * (j + 1))
        (YPost U T.F (T.eb 3) r.at' x st Y n j u) := by
      by_cases e : Y = []
      · rw [if_pos e] at pu
        subst e
        simp only [List.map_nil, List.filter_nil, offP]
        exact Amt.pure ⟨fun _ _ => rfl, fun _ _ => rfl, pu, ocu, u26, uj, hn, rfl, le_rfl, Nat.zero_le _⟩
      · rw [if_neg e] at pu
        exact row_run gp (by omega) hst (fun y _ => by simp [msgQ, hc]) Y n j u e pu ⟨g.fix (u2L_u1 msu) h.fix, ocu, (rsu' _ (by decide)).trans h.sp, by rw [rsu' _ (by decide)]; exact h.s9, u8,
          Chain.frameZ (n := r.es.length) (fun y hy => ku _ (by omega) (by omega)) Y Yl bk.2, uv, (ku _ (by omega) (by omega)).trans h.pt, u26, uj,
          fun y hy => ⟨(ku _ (by omega) (by omega)).trans (h.vr y hy).1, (ku _ (by omega) (by omega)).trans (h.vr y hy).2.1, (h.vr y hy).2.2⟩, u18, (rsu' _ (by decide)).trans h.s8, (rsu' _ (by decide)).trans h.s6⟩ Yl hn hn' hj
    have hp := pairs_row β l r x L ur
    rw [← hY] at hp
    have ho := oldN_append st (Y.map fun y => (x, y)) (pairsP β l r L ur)
    rw [hp, List.filter_append, offP_append, ho, List.length_cons]
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = 30 * (L.length + 1) + 10 * (oldN st (Y.map fun y => (x, y)) + oldN st (pairsP β l r L ur)) + 60 * n + 1 + 13800 * (j + 1) - 21 := ⟨_, rfl⟩
    have q12 : Steps Sign.image s 19 19 u := q1.trans q2
    have hZ1 : 10 * oldN st (Y.map fun y => (x, y)) + 60 * n + 1 + 13800 * (j + 1) ≤ Z := by rw [hZ]; exact bud6 ..
    have hZ2 : 21 + Z ≤ 30 * (L.length + 1) + 10 * (oldN st (Y.map fun y => (x, y)) + oldN st (pairsP β l r L ur)) + 60 * n + 1 + 13800 * (j + 1) := by rw [hZ]; exact bud7 ..
    refine Amt.mono (Q := XPost T U β st l r ur (x :: L) n j s) (Amt.steps (k1 := 21) (K := Z) q12 (by decide) (by decide) (Amt.bind row hZ1 ?_)) hZ2 (fun _ _ _ _ _ h => h)
    subst hZ
    rintro t y κ m hκ ⟨rt, mt, H⟩
    have o2 := lp_out gp mt
    rw [fixA32] at o2
    have mst : MemEqOutside (u2L T.F) s t := fun a ha => (mt a (by
      simp only [u2L, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega)).trans (msu a ha)
    have rst : RegsPreserved luClob s t := fun q hq => (rt q hq).trans (rsu q hq)
    have rst' : RegsPreserved (.x18 :: luClob) s t := rst.mono (fun _ h => List.mem_cons_of_mem _ h)
    rcases y with (_ | ⟨p, a⟩) | ⟨n', j'⟩
    · obtain ⟨a1, a2, a3⟩ := H
      exact Amt.pure ⟨rst', mst, by omega, by rw [hp, ho, List.length_cons]; omega, a1⟩
    · obtain ⟨a1, a2, a3, ⟨y, b1, rfl, b2, b3, b4⟩, a5⟩ := H
      refine Amt.pure ⟨rst', mst, by omega, by rw [hp, ho, List.length_cons]; omega, a1, ?_, Yl y b1, b3, ⟨(o2 _ (by omega)).trans uv.1, (o2 _ (by omega)).trans uv.2.1, uv.2.2⟩, b4, (o2 _ (by omega)).trans u128, a5⟩
      rw [hp, List.filter_append]
      exact List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_map_of_mem b1, b2⟩)
    · obtain ⟨a1, a0, a2, a3, a4, a5, a6, a7⟩ := H
      have t152 : ub t 152 + 24#64 = BitVec.ofNat 64 (T.eb 2) := by rw [ub, u2L_out g mst _ (by omega)]; exact h.w1
      obtain ⟨w, q3, pw, w18, rw', mw⟩ := z_run t a1 (T.eb 2) x ((rst _ (by decide)).trans h.s2) a0.s11 t152 (by omega)
      have f48 : fld 48 t (T.eb 2) x = hd1 L := by
        rw [← h.chL.1]; unfold fld lw; rw [u2L_out g mst _ (by omega)]
      rw [f48] at w18
      have rsw : RegsPreserved (.x18 :: luClob) s w := fun q hq => (rw'.mono (c₂ := .x18 :: luClob) (by decide) q hq).trans (rst' q hq)
      have msw : MemEqOutside (u2L T.F) s w := fun a ha => (mw a).trans (mst a ha)
      have hw := h.move g G (L' := L) rsw msw (a0.same fun q hq => rw' q (by revert hq; cases q <;> decide)) ((rw' _ (by decide)).trans a2) ((mw _).trans a3) w18 h.chL.2 (fun z hz => hL z (by simp [hz]))
      have key := rows_run g G hst hc L n' j' w pw hw (fun z hz => hL z (by simp [hz])) a4 (by omega) (by omega)
      refine Amt.mono (Q := fun t' y' κ' m' => XPost T U β st l r ur (x :: L) n j s t' y' (21 + (κ + κ')) (m + m'))
        (Amt.steps (k1 := 8) (K := 30 * L.length + 10 * oldN st (pairsP β l r L ur) + 60 * n' + 1 + 13800 * (j' + 1)) q3 (by decide) (by decide) (key.mono le_rfl ?_)) (bud4 a6 a5 a7) (fun _ _ _ _ _ h => h)
      rintro t' y' κ' m' - ⟨b1, b2, b3, b4, b5⟩
      refine ⟨fun q hq => (b1 q hq).trans (rsw q hq), fun a ha => (b2 a ha).trans (msw a ha), by omega, by rw [hp, ho, List.length_cons]; exact bud5 (n' := n') a6 a7 b4, ?_⟩
      rcases y' with (_ | ⟨p, a⟩) | ⟨n'', j''⟩
      · exact b5
      · obtain ⟨c1, c2, c3⟩ := b5
        exact ⟨c1, by rw [hp, List.filter_append]; exact List.mem_append_right _ c2, c3⟩
      · exact b5


end Alias29.Images.FieldTree.Sr.UO

