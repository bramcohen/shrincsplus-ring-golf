import Alias29JointLoopHit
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
variable {U : Up} {F pt EB N : Nat} {P : Nat → Node} {v : Node}
/-! ### All together -/

/-- Memory of the offers without the two indices in the heap. -/
def u1R0 (F : Nat) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 152), (0x1260, 0x1310), (Tab.sa 1 + 24, Tab.sa 1 + 32), (F - 48, F), (F + 136, F + 144)]

theorem u1R0_sub {T : Tab} {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) : MemEqOutside (u1R T) s t := fun x hx => h x (by
  simp only [u1R0, u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)

/-- No node has memory behind the tables. -/
theorem ownE {T : Tab} (h : TabOK T) {i a : Nat} (hi : i < 2 * T.tip0) (ho : Own T i a) : a < MS_TAB_END := (Own.rangeZ h hi ho).2

/-- Facts about the addresses of one call. -/
structure GU (T : Tab) (U : Up) : Prop where
  ok : TabOK T
  tu : TabU T
  up : UpOK U
  F : MS_TAB_END + 48 ≤ T.F
  F2 : T.F + 144 ≤ U.m
  tb : T.F + 144 ≤ T.tb
  hp : 0x5000 ≤ T.hp

theorem GU.nums {T : Tab} {U : Up} (g : GU T U) : T.F % 8 = 0 ∧ T.F + 144 ≤ U.m ∧ Pre.RODATA_LO + 512 ≤ 2 ^ 24 ∧ U.m + 128 ≤ 2 ^ 24 ∧ 0x200000 ≤ MS_TAB_END ∧ T.tb % 8 = 0 ∧ T.tb + 640 ≤ 2 ^ 24 ∧
    T.hp % 8 = 0 ∧ T.hp + 128 * T.tip0 ≤ 0x110000 ∧ 2 ≤ T.tip0 := by
  have h1 := g.up.m; have h2 := roLo; have h3 := g.F2; have h4 := tabE
  have h5 : T.tb + 640 ≤ 2 ^ 24 := g.ok.tb.2
  exact ⟨g.ok.F.1, by omega, by omega, by omega, h4, g.ok.tb.1, h5, g.ok.hp.1, g.ok.hp.2, g.ok.tip0.1⟩

/-- A word that the offers do not write. -/
theorem out1 {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (a : Nat)
    (ha : UB + 96 ≤ a ∧ a < UB + 112 ∨ T.hp + 128 ≤ a ∧ a < Tab.sa 1 + 24 ∨ Tab.sa 1 + 32 ≤ a ∧ a < MS_TAB_END ∨ T.F ≤ a ∧ a < T.F + 136 ∨ T.F + 144 ≤ a ∧ a < 2 ^ 64) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine h _ ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

theorem GU.env {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (e : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x22], t.getReg r = s.getReg r)
    (h21 : t.getReg .x21 = s.getMem (BitVec.ofNat 64 (T.tb + 8))) (h23 : t.getReg .x23 = s.getMem (BitVec.ofNat 64 (T.tb + 16))) : Env T t := by
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  have hs : Tab.sa 1 = 0x110020 := rfl
  refine ⟨(hr _ (by decide)).trans e.sp, (hr _ (by decide)).trans e.s2, (hr _ (by decide)).trans e.s3, (hr _ (by decide)).trans e.s4, ?_, (hr _ (by decide)).trans e.s6, ?_, fun d hd k hk => ?_, fun i i1 i2 => ?_⟩
  · rw [h21, ← g.tu.r1]; exact e.tab 0 (by decide) 1 (by decide)
  · rw [h23, ← g.tu.r2]; exact e.tab 0 (by decide) 2 (by decide)
  · exact (out1 g h _ (by omega)).trans (e.tab d hd k hk)
  · have key : ∀ x < 64, t.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) = s.getMem (BitVec.ofNat 64 (T.hp + 64 * i + x)) := fun x hx => out1 g h _ (by omega)
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
    have e8 : ∀ x, BitVec.ofNat 64 x + 8#64 = BitVec.ofNat 64 (x + 8) := fun x => ad8 x 8
    have e16 : ∀ x, BitVec.ofNat 64 x + 16#64 = BitVec.ofNat 64 (x + 16) := fun x => ad8 x 16
    rw [e8] at a1 b1; rw [e16] at a2 b2
    refine ⟨⟨(key 0 (by omega)).trans a0, ?_, ?_⟩, (key 32 (by omega)).trans b0, ?_, ?_⟩
    · rw [e8]; exact (key 8 (by omega)).trans a1
    · rw [e16]; exact (key 16 (by omega)).trans a2
    · rw [e8]; exact (key 40 (by omega)).trans b1
    · rw [e16]; exact (key 48 (by omega)).trans b2

theorem GU.own {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R T) s t) (j a : Nat) (h2 : 2 ≤ j) (hj : j < 2 * T.tip0) (ho : Own T j a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := ownE g.ok hj ho
  refine out1 g h a (.inr (.inr (.inl ⟨?_, h1⟩)))
  rcases ho with h | ⟨hN, h | h | h⟩
  · unfold Tab.sa at h ⊢; omega
  · have := (g.ok.eb j hN).2.2.1; omega
  · have := (g.ok.lb j hN).2.2.1; omega
  · have := (g.ok.ub j hN).2.2.1; omega

theorem GU.fix {T : Tab} {U : Up} (g : GU T U) {s t : MachineState} (h : MemEqOutside (u1R0 T.F) s t) (fx : UFix U s) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have hy := g.up.y
  have hs : Tab.sa 1 = 0x110020 := rfl
  have k : ∀ n, (UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => h _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(k _ (by omega)).trans fx.hd, (k _ (by omega)).trans fx.tree, (k _ (by omega)).trans fx.z6, (k _ (by omega)).trans fx.z7, (k _ (by omega)).trans fx.cr, (k _ (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact k _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact k _ (by omega)

theorem ptU_cases (st : Nat) : st % 2 = 1 ∧ ptU st = UB + 32 ∧ fixA (ptU st) = UB + 16 ∨ st % 2 = 0 ∧ ptU st = UB + 16 ∧ fixA (ptU st) = UB + 32 := by
  rcases Nat.mod_two_eq_zero_or_one st with h | h
  · right; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]
  · left; refine ⟨h, ?_, ?_⟩ <;> simp [ptU, h, fixA]

/-- `u1_offers` up to its loop. -/
theorem start_run (hb : SrAt Sign.image Sign.PC_CODE_ms_search) {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {β N0 k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = u1P 0)
    (hF : Fits T c (.join β N0 tl tr) 1 k 0) (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N0 tl tr 1 0 [] h s) (hu : UAt T U n j s) (x : Nat) (ps : List Nat)
    (hx : x < (if h.s % 2 = 1 then h.l else h.r).es.length) (w1 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 16)) = BitVec.ofNat 64 x)
    (w2 : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 24)) = BitVec.ofNat 64 (hd1 ps)) (w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps) (hps : ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length) :
    GP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length ∧
    ∃ t k c, k ≤ 59 ∧ c ≤ 59 ∧ Steps Sign.image s k c t ∧ t.pc = u1P 28 ∧ LP U T.F (ptU h.s) (T.eb (2 + h.s % 2)) (if h.s % 2 = 1 then h.r else h.l).es.length (if h.s % 2 = 1 then h.r else h.l).at'
      ((if h.s % 2 = 1 then h.l else h.r).at' x) ps n j t ∧ ub t 128 = BitVec.ofNat 64 x ∧ RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t ∧ MemEqOutside (u1R0 T.F) s t ∧
      ∀ y, UB + 144 ≤ y → y < 2 ^ 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨n', ⟨⟨r8, r9⟩, r24, r25⟩, -⟩ := hA
  obtain ⟨-, l1, -, -, -, l6, l7⟩ := hH.lazy
  have nl := l6.nodeZ (by decide)
  have nr := l7.nodeZ (by decide)
  have N2 : T.Nd 2 := ⟨by omega, by omega⟩
  have N3 : T.Nd 3 := ⟨by omega, by omega⟩
  -- entries of a child lie in the tables
  have bd : ∀ i, T.Nd i → T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ MS_TAB_END ∧ T.room i < 2 ^ 16 := fun i hi => by
    obtain ⟨-, b2, b3, -⟩ := g.ok.eb i hi
    obtain ⟨-, b5, b6⟩ := g.ok.cap i hi
    have := ownE (a := T.eb i + 24 * T.room i - 1) g.ok hi.2 (.inr ⟨hi, .inl ⟨by omega, by omega⟩⟩)
    exact ⟨b2, b3, by omega, b6⟩
  have b2 := bd 2 N2; have b3 := bd 3 N3
  have rl : h.l.es.length ≤ T.room 2 := nl.room
  have rr : h.r.es.length ≤ T.room 3 := nr.room
  have el : ∀ y < h.l.es.length, Val s (T.eb 2 + 24 * y) (h.l.at' y) := fun y hy => (nl.ents y hy).1
  have er : ∀ y < h.r.es.length, Val s (T.eb 3 + 24 * y) (h.r.at' y) := fun y hy => (nr.ents y hy).1
  -- one statement for both sides
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = T.eb (2 + h.s % 2) := ⟨_, rfl⟩
  obtain ⟨EX, hEX⟩ : ∃ EX, EX = T.eb (3 - h.s % 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = if h.s % 2 = 1 then h.r else h.l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = if h.s % 2 = 1 then h.l else h.r := ⟨_, rfl⟩
  rw [← hEB] at w3 ⊢
  rw [← hS] at hps ⊢
  rw [← hV] at hx ⊢
  have side : (EB % 8 = 0 ∧ 0x190000 ≤ EB ∧ EB + 24 * S.es.length ≤ MS_TAB_END ∧ S.es.length < 2 ^ 16) ∧ (EX % 8 = 0 ∧ 0x190000 ≤ EX ∧ EX + 24 * V.es.length ≤ MS_TAB_END) ∧
      (∀ y < S.es.length, Val s (EB + 24 * y) (S.at' y)) ∧ ∀ y < V.es.length, Val s (EX + 24 * y) (V.at' y) := by
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0
    · simp only [h0, Nat.zero_ne_one, if_false, Nat.add_zero, Nat.sub_zero] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, el, er⟩
    · simp only [h0, if_true, Nat.reduceAdd, Nat.reduceSub] at hEB hEX hS hV
      subst hEB hEX hS hV
      exact ⟨by omega, by omega, er, el⟩
  obtain ⟨sb, sx, vb, vx⟩ := side
  have gp : GP U T.F (ptU h.s) EB S.es.length := ⟨g.up, by rcases ptU_cases h.s with h | h <;> omega, g.ok.F.1, by omega, h2, sb.1, by omega, sb.2.2.1, sb.2.2.2⟩
  refine ⟨gp, ?_⟩
  obtain ⟨a, ka, hka, sa, pa, a27, a5, a7, a10, a11, a30, a31, ra, ma⟩ := pA_run s hpc (Tab.sa 1) x h.s r24 (by omega) w1 l1
  obtain ⟨b, sb', pb, b1, rb, mb⟩ := pC_run a pa
  have rab : ∀ r, r ∉ [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31] → b.getReg r = s.getReg r := fun r hr => by
    rw [rb.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr, ra.mono (c₂ := [Reg.x1, .x5, .x7, .x10, .x11, .x27, .x30, .x31]) (by decide) r hr]
  have mab : ∀ y, b.getMem y = s.getMem y := fun y => (mb y).trans (ma y)
  have eb' : Env T b := ⟨(rab _ (by decide)).trans e.sp, (rab _ (by decide)).trans e.s2, (rab _ (by decide)).trans e.s3, (rab _ (by decide)).trans e.s4, (rab _ (by decide)).trans e.s5,
    (rab _ (by decide)).trans e.s6, (rab _ (by decide)).trans e.s7, fun d hd k hk => (mab _).trans (e.tab d hd k hk), fun i i1 i2 => by
      obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := e.inp i i1 i2
      exact ⟨⟨(mab _).trans a0, (mab _).trans a1, (mab _).trans a2⟩, (mab _).trans b0, (mab _).trans b1, (mab _).trans b2⟩⟩
  obtain ⟨d, ⟨kd, cd, hkd, hcd, sd⟩, d10, d11, pd, rd, md⟩ := kids_spec hb g.ok b 1 _ _ pb eb' le_rfl (by omega) ⟨(rab _ (by decide)).trans r8, (rab _ (by decide)).trans r9⟩
    ((rb _ (by decide)).trans a10) ((rb _ (by decide)).trans a11)
  rw [b1, show u1P 15 &&& ~~~1#64 = u1P 15 by decide] at pd
  obtain ⟨f, kf, hkf, sf, pf, f25, f10, rf, mf⟩ := pD_run d pd h.s (by rw [rd _ (by decide), rb _ (by decide), a5])
  have f10' : f.getReg .x10 = BitVec.ofNat 64 (EX + 24 * x) := by
    rw [f10, d10, d11, hEX]
    rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
  have f25' : f.getReg .x25 + 24#64 = BitVec.ofNat 64 EB := by
    have : f.getReg .x25 = BitVec.ofNat 64 (EB + 24 * (2 ^ 64 - 1)) := by
      rw [f25, d10, d11, hEB]
      rcases Nat.mod_two_eq_zero_or_one h.s with h0 | h0 <;> simp [h0]
    rw [this, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 (24 * (2 ^ 64 - 1)) + 24#64 = 0#64 by decide, BitVec.add_zero]
  have rsf : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] → f.getReg r = s.getReg r := fun r hr => by
    rw [rf.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr,
      rd.mono (c₂ := [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31]) (by decide) r hr]
    exact rab r (fun h => hr (by revert h; cases r <;> decide))
  have kaf : ∀ r ∈ [Reg.x7, .x27, .x30, .x31], f.getReg r = a.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [rf _ (by decide), rd _ (by decide), rb _ (by decide)]
  have msf : ∀ y, f.getMem y = s.getMem y := fun y => by rw [mf, md, mab]
  have pc := ptU_cases h.s
  obtain ⟨p, hp⟩ : ∃ p, p = ptU h.s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = fixA (ptU h.s) := ⟨_, rfl⟩
  obtain ⟨l, sl, pl, rl', ml⟩ := pF_run f pf (EX + 24 * x) q p x (by omega) (by omega) f10' (by rw [kaf _ (by decide), a30, hq]) (by rw [kaf _ (by decide), a31, hp]) (by rw [kaf _ (by decide), a7]) (by rw [kaf _ (by decide), a27])
  have l27 : l.getReg .x27 = BitVec.ofNat 64 UB := by rw [rl' _ (by decide), kaf _ (by decide), a27]
  have msl : MemEqOutside (u1R0 T.F) s l := fun y hy => by
    simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy
    rw [ml, if_neg, if_neg, if_neg, if_neg, msf] <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hy; omega)
  have kl : ∀ y, y < 2 ^ 64 → (UB + 112 ≤ y ∧ y < UB + 128 ∨ UB + 144 ≤ y) → l.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y0 y1 => by
    rw [ml, if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), if_neg (ofN_ne y0 (by omega) (by omega)), msf]
  obtain ⟨o, so, po, o1, o8, o26, ro, mo⟩ := pH_run l pl (Tab.sa 1) (by rw [rl' _ (by decide), rsf _ (by decide)]; exact r24) (by omega) l27
  have mso : MemEqOutside (u1R0 T.F) s o := fun y hy => (mo y).trans (msl y hy)
  have l136 : ub l 136 = BitVec.ofNat 64 p := by rw [ub, ml, if_pos rfl]
  obtain ⟨t, st, pt, oc, rt, mt⟩ := const_run o po U p g.up ((ro _ (by decide)).trans l27) (g.fix mso hu.fix) ((mo _).trans l136)
  rw [o1, show u1P 28 &&& ~~~1#64 = u1P 28 by decide] at pt
  have mlt : ∀ y, t.getMem y = l.getMem y := fun y => (mt y).trans (mo y)
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mlt y).trans (msl y hy)
  have kt := fun y y0 y1 => (mlt (BitVec.ofNat 64 y)).trans (kl y y0 y1)
  refine ⟨t, _, _, ?_, ?_, (((((sa.trans sb').trans sd).trans sf).trans sl).trans so).trans st, pt, ?_, ?_, ?_, mst, fun y y1 y0 => kt y y0 (.inr y1)⟩
  · omega
  · omega
  · rw [← hp]
    refine ⟨g.fix mst hu.fix, oc, ?_, ?_, ?_, ?_, ?_, (mlt _).trans l136, ?_, ?_, fun y hy => ?_⟩
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), rsf _ (by decide), e.sp]
    · rw [rt _ (by decide), ro _ (by decide), rl' _ (by decide), f25']
    · rw [rt _ (by decide), o8, kl _ (by omega) (by omega), w2]
    · exact Chain.frameZ (n := S.es.length) (fun y hy => kt _ (by omega) (by omega)) ps hps w3
    · rw [hp, ← hq]
      refine ⟨?_, ?_, (vx x hx).2.2⟩
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).1
      · rw [mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl, msf]; exact (vx x hx).2.1
    · rw [rt _ (by decide), o26]; exact (kl _ (by omega) (by omega)).trans hu.n
    · exact (kt _ (by omega) (by omega)).trans hu.j
    · exact ⟨(kt _ (by omega) (by omega)).trans (vb y hy).1, (kt _ (by omega) (by omega)).trans (vb y hy).2.1, (vb y hy).2.2⟩
  · rw [ub, mlt, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
  · intro r hr
    have h1 : r ∉ ucClob := fun h => hr (by revert h; cases r <;> decide)
    have h2 : r ∉ [Reg.x1, .x8, .x26] := fun h => hr (by revert h; cases r <;> decide)
    have h3 : r ∉ [Reg.x5, .x6] := fun h => hr (by revert h; cases r <;> decide)
    have h4 : r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x25, .x27, .x28, .x29, .x30, .x31] := fun h => hr (by revert h; cases r <;> decide)
    rw [rt r h1, ro r h2, rl' r h3, rsf r h4]

/-- End of `u1_offers`. An accepted pair: at `acc`, with the own cycles `ex` for `u_hit`. -/
def U1Post (b fail acc : Word) (ex : Nat) (T : Tab) (U : Up) (β N n j : Nat) (tl tr : Tr) (h : HalfP) (s t : MachineState) (r : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat)) (κ m : Nat) : Prop :=
  RegsPreserved allClob s t ∧ MemEqOutside (u1R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧
  match r with
  | .inr (n', j') => t.pc = ad b 48 ∧ Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧ 1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧
      κ ≤ 66 + 58 * m + 13800 * (j - j')
  | .inl none => t.pc = fail ∧ κ ≤ 66 + 58 * m + 13800 * (j + 1)
  | .inl (some (p, a)) => t.pc = acc ∧ Env T t ∧ p ∈ h.q ∧ LazyAt T t (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) ∧ ub t 144 = 1#64 ∧
      t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
      t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
      (∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)) ∧ κ ≤ ex + 58 * m + 13800 * (j + 1)

theorem bud1 {L q j : Nat} (h : q = L) : 59 + (58 * L + 13800 * (j + 1) + 80) ≤ 150 + 58 * q + 13800 * (j + 1) := by
  generalize 13800 * (j + 1) = x; omega
/-- The 100 cycles between `cWd` and 13,800 pay for `u_hit`. -/
theorem bud2 (j : Nat) : 13800 * (j + 1) + 100 ≤ cWd * (j + 1) := by
  have : cWd * (j + 1) = 13800 * (j + 1) + 100 * (j + 1) := by rw [← Nat.add_mul]
  rw [this]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)) _

theorem lu_all : ∀ r, r ∉ allClob → r ∉ (.x9 :: .x23 :: .x25 :: .x27 :: luClob : List Reg) := by intro r; cases r <;> decide

/-- **All partners of a new entry**, with an accepted pair up to the last jump of `u_hit`. -/
theorem u1_run (hb : SrAt Sign.image Sign.PC_CODE_ms_search) {T : Tab} {U : Up} (g : GU T U) {c : Ctx} {β N k n j : Nat} {tl tr : Tr} {h : HalfP} {s : MachineState} (hpc : s.pc = Sign.PC_CODE_u1_offers)
    (hF : Fits T c (.join β N tl tr) 1 k 0) (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (e : Env T s) (hA : AtJ T s 1 0) (hH : HalfOK T β N tl tr 1 0 [] h s) (hq : h.q ≠ [])
    (hu : UAt T U n j s) (hn : 1 ≤ n) (hn' : n < 2 ^ 32) (hj : j < 2 ^ 32) :
    Amt Sign.image s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) (150 + 58 * h.q.length + 13800 * (j + 1))
      (U1Post Sign.PC_CODE_ms_search ufP (uhP 20) 139 T U β N n j tl tr h s) := by
  have hB : UB = 0x4900 := rfl
  have hs : Tab.sa 1 = 0x110020 := rfl
  have h1 := g.nums; have h2 := g.F; have h3 := g.F2; have h4 := g.hp; have h5 := g.tb
  obtain ⟨l0, l1, ⟨x, ps, w0, w1, w2, w3⟩, l4, l5, l6, l7⟩ := hH.lazy
  have w3 : Chain 32 s (T.eb (2 + h.s % 2)) ps := w3
  have w0' : h.q = ps.map (prU h.s x) := w0
  have ne : ps ≠ [] := fun h' => hq (by rw [w0', h']; rfl)
  have hbd : x < (if h.s % 2 = 1 then h.l else h.r).es.length ∧ ∀ y ∈ ps, y < (if h.s % 2 = 1 then h.r else h.l).es.length := by
    have q1 : ∀ y ∈ ps, (prU h.s x y).1 < h.l.es.length ∧ (prU h.s x y).2 < h.r.es.length := fun y hy => l5 _ (by rw [w0']; exact List.mem_map_of_mem hy)
    obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil ps ne
    by_cases o : h.s % 2 = 1
    · simp only [prU, if_pos o] at q1 ⊢; exact ⟨(q1 y0 hy0).1, fun y hy => (q1 y hy).2⟩
    · simp only [prU, if_neg o] at q1 ⊢; exact ⟨(q1 y0 hy0).2, fun y hy => (q1 y hy).1⟩
  obtain ⟨gp, u, ku, cu, hku, hcu, su, pu, lp, u128, ru, mu, ku'⟩ := start_run hb g (hpc.trans (by decide)) hF e hA hH hu x ps hbd.1 w1 w2 w3 hbd.2
  obtain ⟨n0, ⟨⟨-, r9⟩, r24, -⟩, -⟩ := hA
  have pc := ptU_cases h.s
  have key := loop_run gp (c := c) (k := k) (l := h.l) (r := h.r) (f := prU h.s x) (fun y _ => (msgQ_ask hc h x y).symm) ps n j u ne pu lp hbd.2 hn hn' hj
  rw [← w0'] at key
  have len : h.q.length = ps.length := by rw [w0', List.length_map]
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  refine Amt.mono (Q := U1Post Sign.PC_CODE_ms_search ufP (uhP 20) 139 T U β N n j tl tr h s) (Amt.steps (k1 := 59) (K := 58 * ps.length + 13800 * (j + 1) + 80) su hku hcu (Amt.bind key (Nat.le_add_right _ _) ?_)) (bud1 len)
    (fun _ _ _ _ _ h => h)
  rintro t r κ m hκ ⟨rt, mt, H⟩
  have mst : MemEqOutside (u1R0 T.F) s t := fun y hy => (mt y (by
    simp only [u1R0, offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hy ⊢; omega)).trans (mu y hy)
  have o2 := lp_out gp mt
  have rst : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s t := fun r hr => by rw [rt r (fun h => hr (by simp [h])), ru r hr]
  have t2 : t.getReg .x2 = BitVec.ofNat 64 T.F := (rst _ (by decide)).trans e.sp
  have t27 : t.getReg .x27 = BitVec.ofNat 64 UB := (rt _ (by decide)).trans lp.oc.s11
  have kt : ∀ y, UB + 144 ≤ y → y < MS_TAB_END → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y y1 y2 => (o2 y (by omega)).trans (ku' y y1 (by omega))
  have tw : ub t 144 = 0#64 := (kt _ (by omega) (by omega)).trans hu.w
  have tF : t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb := (out1 g (u1R0_sub mst) _ (by omega)).trans hu.tb
  have tT : ∀ y, y < 640 → t.getMem (BitVec.ofNat 64 (T.tb + y)) = s.getMem (BitVec.ofNat 64 (T.tb + y)) := fun y hy => out1 g (u1R0_sub mst) _ (by omega)
  have row1 : T.row 1 = T.tb := by unfold Tab.row; rw [show Nat.log2 1 = 0 by decide]; rfl
  have sub : ∀ {v : MachineState}, MemEqOutside (u1R T) s v → LazyAt T v tl 2 (min ((h.s + 1) / 2) h.l.es.length) h.l ∧ LazyAt T v tr 3 (min (h.s / 2) h.r.es.length) h.r := fun {v} hv => by
    obtain ⟨-, -, -, -, -, f6, f7⟩ := hF
    exact ⟨LazyAt.frameZ g.ok f6 (by decide) (fun i hi hi' a ha => g.own hv i a hi.geZ hi' ha) l6, LazyAt.frameZ g.ok f7 (by decide) (fun i hi hi' a ha => g.own hv i a (by have := hi.geZ; omega) hi' ha) l7⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · -- failed
    obtain ⟨pt, m1, m2⟩ := H
    exact Amt.pure ⟨fun r hr => rst r (lu_all r hr), u1R0_sub mst, t2, m1, pt, by omega⟩
  · -- accepted
    obtain ⟨pt, m1, m2, ⟨y, hy, rfl, t21⟩, ds, d1, d2, d3⟩ := H
    have hN := gp.N1
    have yb := hbd.2 y hy
    obtain ⟨v, kv, cv, hkv, hcv, sv, pv, v6, v5, rv, mv⟩ := hA_run t pt (T.eb (2 + h.s % 2)) y x h.s (by omega) (by rw [rt _ (by decide)]; exact lp.s9) t21 t27 ((o2 _ (by omega)).trans u128) ((o2 _ (by omega)).trans lp.pt)
    have v19 : v.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [rv _ (by decide), rst _ (by decide), e.s3]
    obtain ⟨w, sw, pw, w9, w21, w23, rw', mw⟩ := hC_run v pv T.hp T.F T.tb v19 (by omega) (by omega) ((rv _ (by decide)).trans t27) ((rv _ (by decide)).trans t2) h1.1 (by omega) (by omega)
      ((mv _).trans tw) ((mv _).trans tF)
    rw [v5, v6] at mw
    have msw : MemEqOutside (u1R T) s w := fun z hz => by
      rw [mw, if_neg, if_neg, if_neg, mv, u1R0_sub mst z hz] <;>
        (simp only [u1R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ UB + 144 → z ≠ T.hp + 120 → z ≠ T.hp + 88 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 z3 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2), if_neg (ofN_ne z0 (by omega) z3), mv]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rv r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env msw e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, mv, tT _ (by omega)]) (by rw [w23, mv, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub msw
    have wL : LazyAt T w (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := by
      refine ⟨fun h => absurd rfl h, ?_, ⟨x, ps, w0, ?_, ?_, ?_⟩, l4, l5, s6, s7⟩
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1
      · rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w2
      · have gE := gp.E2; have gE1 := gp.E1
        show Chain 32 w (T.eb (2 + h.s % 2)) ps
        exact Chain.frameZ (n := (if h.s % 2 = 1 then h.r else h.l).es.length) (fun z hz => by rw [kw _ (by omega) (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]) ps hbd.2 w3
    refine (Amt.steps (k1 := 80) (K := 0) (sv.trans sw) (by omega) (by omega) (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), msw, (rsw _ (by decide)).trans e.sp, m1, pw, ew, by rw [w0']; exact List.mem_map_of_mem hy, wL, by rw [ub, mw, if_pos rfl], ?_, w9, ?_, ?_, ⟨ds, d1, d2, fun i hi => ?_⟩, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega) (by omega), tF]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · rw [mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl]
    · have hL := (numU g.up.y.2).2.1
      rw [← d3 i hi, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm]
      exact kw _ (by omega) (by omega) (by omega) (by omega)
  · -- go on
    obtain ⟨pt, t26, tj, m1, m2, m3, m4, m5⟩ := H
    obtain ⟨w, sw, pw, w8, w9, w21, w23, rw', mw⟩ := eA_run t pt (Tab.sa 1) T.F T.tb n' ((rst _ (by decide)).trans r24) (by omega) t27 t26 t2 (by omega) (by omega) tF (by omega) (by omega) (by omega) (by omega)
    have msw : MemEqOutside (u1R0 T.F) s w := fun z hz => by
      rw [mw, if_neg, if_neg, mst z hz] <;>
        (simp only [u1R0, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hz; omega)
    have kw : ∀ z, z < 2 ^ 64 → z ≠ Tab.sa 1 + 24 → z ≠ UB + 112 → w.getMem (BitVec.ofNat 64 z) = t.getMem (BitVec.ofNat 64 z) := fun z z0 z1 z2 => by
      rw [mw, if_neg (ofN_ne z0 (by omega) z1), if_neg (ofN_ne z0 (by omega) z2)]
    have rsw : RegsPreserved (.x9 :: .x23 :: .x25 :: .x27 :: luClob) s w := fun r hr => by
      rw [rw' r (fun h => hr (by revert h; cases r <;> decide)), rst r hr]
    have ew : Env T w := g.env (u1R0_sub msw) e (fun r hr => rsw r (by revert hr; cases r <;> decide)) (by rw [w21, tT _ (by omega)]) (by rw [w23, tT _ (by omega)])
    obtain ⟨s6, s7⟩ := sub (u1R0_sub msw)
    refine (Amt.steps (k1 := 7) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    refine ⟨fun r hr => rsw r (lu_all r hr), u1R0_sub msw, (rsw _ (by decide)).trans e.sp, by omega, pw, ew, ⟨(w.getReg .x25).toNat, ⟨⟨w8, by rw [w9, row1]⟩, (rsw _ (by decide)).trans r24, by simp⟩, fun h => absurd rfl h⟩,
      ⟨⟨fun h => absurd rfl h, ?_, ⟨x, [], rfl, ?_, by rw [mw, if_pos rfl]; rfl, trivial⟩, l4, fun _ h => absurd h List.not_mem_nil, s6, s7⟩, hH.ll, hH.lr, hH.el, hH.er⟩,
      ⟨g.fix msw hu.fix, by rw [ub, mw, if_neg (ofN_ne (by omega) (by omega) (by omega)), if_pos rfl], (kw _ (by omega) (by omega) (by omega)).trans tj, (kw _ (by omega) (by omega) (by omega)).trans tw,
        (kw _ (by omega) (by omega) (by omega)).trans tF⟩, m1, by omega, by omega, m4, by omega⟩
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact l1
    · rw [kw _ (by omega) (by omega) (by omega), kt _ (by omega) (by omega)]; exact w1

/-- **All partners of a new entry**, up to the twin check (word 69): the last jump of `u_hit` added. -/
theorem u1Spec_SG (hb : SrAt Sign.image Sign.PC_CODE_ms_search) : U1Spec Sign.image Sign.PC_CODE_ms_search Sign.PC_CODE_u1_offers ufP := by
  intro s T U c β N k n j tl tr h hpc hT hT' hF hU h1 h2 h3 h4 hc e hA hH hq hu hn hn' hj
  have bj := bud2 j
  have key := u1_run hb (g := ⟨hT, hT', hU, h1, h2, h3, h4⟩) hpc hF hc e hA hH hq hu hn hn' hj
  rw [← bind_pure (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j)]
  generalize hX : cWd * (j + 1) = X at bj ⊢
  generalize hY : 13800 * (j + 1) = Y at bj key
  refine Amt.bind key (by omega) ?_
  rintro t r κ m hκ ⟨a1, a2, a3, a4, H⟩
  rcases r with (_ | ⟨p, a⟩) | ⟨n', j'⟩
  · exact Amt.pure ⟨a1, a2, a3, a4, H.1, by have := H.2; rw [hY] at this; omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨ds, d1, d2, d3⟩, b10⟩ := H
    rw [hY] at b10
    obtain ⟨w, sw, pw, rw', mw⟩ := hG_run t b1
    have ew : Env T w := ⟨(rw' _).trans b2.sp, (rw' _).trans b2.s2, (rw' _).trans b2.s3, (rw' _).trans b2.s4, (rw' _).trans b2.s5, (rw' _).trans b2.s6, (rw' _).trans b2.s7,
      fun d hd k hk => (mw _).trans (b2.tab d hd k hk), fun i i1 i2 => by
        obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := b2.inp i i1 i2
        exact ⟨⟨(mw _).trans a0, (mw _).trans a1, (mw _).trans a2⟩, (mw _).trans b0, (mw _).trans b1, (mw _).trans b2⟩⟩
    refine (Amt.steps (k1 := 1) (K := 0) sw le_rfl le_rfl (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨fun r hr => (rw' r).trans (a1 r hr), fun x hx => (mw x).trans (a2 x hx), (rw' _).trans a3, a4, pw, ew, b3, LazyAt.frameZ hT hF le_rfl (fun _ _ _ _ _ => mw _) b4, (mw _).trans b5, (mw _).trans b6,
      (rw' _).trans b7, (mw _).trans b8, (mw _).trans b9, ⟨ds, d1, d2, fun i hi => (mw _).trans (d3 i hi)⟩, by omega⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := H
    exact Amt.pure ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)⟩

theorem srAtU : SrAt Sign.image Sign.PC_CODE_ms_search :=
  ⟨(by decide : Sign.PC_CODE_ms_go = Sign.PC_CODE_ms_search - 64#64) ▸ Sections.sign_CODE_ms_go_at, Sections.sign_CODE_ms_search_at, Sections.sign_CODE_ms_base_at, Sections.sign_CODE_ms_kids_at, Sections.sign_CODE_ms_hjoin_at, Sections.sign_CODE_ms_htip_at, Sections.sign_CODE_ms_append_at, Sections.sign_CODE_ms_link_at,
    Sections.sign_CODE_ms_mark_at, Sections.sign_CODE_ms_twins_at, Sections.sign_CODE_ms_pair_at, Sections.sign_CODE_ms_next_pair_at, Sections.sign_CODE_ms_read_at, Sections.sign_CODE_hout_nodem_at, Sections.sign_CODE_hash_merge_m_at⟩

/-- `U1Spec` without hypotheses. -/
theorem u1Spec : U1Spec Sign.image Sign.PC_CODE_ms_search Sign.PC_CODE_u1_offers ufP := u1Spec_SG srAtU


end Alias29.Images.FieldTree.Sr.UO

