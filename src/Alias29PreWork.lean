import Alias29PreTools
/- Adapted from 2756 Match/Machine/SignPre0. -/
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (Ret MemEqOutside)
open Startup (callerClob rv64_divu_ofNat)
open Alias29.Images.Tree (htN htHeight)
open Sr (mTop SKIP_K)
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
open Alias29.Images.Tree (mulCode coefCode)
open Sr (MS_TAB_END StackMS)
abbrev RO_MS : Nat := 0xffe7f0

def Work (seed : BitVec 128) (pos lf : Nat) : OracleComp HashSpec (List Nat × Node) := do
  let co ← coefsM seed 0 (pos/512) (lf/12)
  let y ← htLeafM 0 (pos/512) (lf ^^^ 1) co []
  pure (co,y.1)
def ranges (s : MachineState) := [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0),
    (0x4000, 0x41a0), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 152), stk s 208]
structure Prepared (s : MachineState) (pos lf : Nat) (t : MachineState) (y : List Nat × Node) (c : ExecCost) : Prop where
  pc : t.pc = Sign.PC_CODE_bgs_sign
  ra : t.getReg .x1 = s.getReg .x1
  regs : RegsPreserved callerClob s t
  mem : MemEqOutside (ranges s) s t
  ub : UBFAt t (pos/512) lf (y.2.toNat % htCarryT 0) (BitVec.ofNat 64 RODATA_LO)
  node : NodeAt t ADDR_AUTH0 y.2
  small : InLeaf 0 y.2
  co : CoefAt t 0x6400#64 y.1
  length : y.1.length = grpCoefs 0 (lf/12)
  cost : Cost c 285000 1128

set_option maxHeartbeats 480000 in
theorem work {s : MachineState} {seed : BitVec 128} {pos lf : Nat}
    (hpc : s.pc = Sign.PC_CODE_hs_pre0) (hro : MetaV s (BitVec.ofNat 64 RODATA_LO) 0)
    (g0 : s.getMem 4320#64 = BitVec.ofNat 64 pos) (g1 : s.getMem 4328#64 = BitVec.ofNat 64 lf)
    (hp : pos < 2 ^ 40) (hlf : lf < 512) (hseed : SkSeedInMem s seed)
    (hsp : StackMS s 320) (hspR : (s.getReg .x2).toNat ≤ RO_MS) :
    SimRun Sign.image s (Work seed pos lf) 269000 (Prepared s pos lf) := by
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hB : MS_TAB_END = 14495744 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hA : ADDR_UB = 0x4900 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F, hF⟩ : ∃ F, F + 48 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 48) := BitVec.eq_of_toNat_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hF.symm)
  have hF8 : F % 8 = 0 := by omega
  have hxN : lf ^^^ 1 < htN 0 := Nat.xor_lt_two_pow (n := 9) hlf (by decide)
  -- the frame and the arguments of `hs_coefs`
  obtain ⟨u0, s0, p0, x0, r0, m0⟩ := q0_run hpc (by omega) h2
  obtain ⟨u1, s1, p1, w0, w8, w16, w24, w32, r1, m1⟩ := q1_run p0 hF8 (by omega) x0

  have initial : MemEqOutside [(F,F+48)] s u1 := fun a h => (m1 a h).trans (m0 a)
  have mv1 := mv_keep hro initial (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have i0 := (fr (a:=4320) initial (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans g0
  have i1 := (fr (a:=4328) initial (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans g1
  obtain ⟨u2, s2, p2, a1, a20, a27, a21, a22, a14, r2, m2⟩ := q2_run p1 mv1.h i0 i1 hp
  have mv2 := mv_keep (rs:=[]) mv1 (fun a _ => m2 a) (by simp)
  obtain ⟨u3, s3, p3, b10, b11, b12, b13, r3, m3⟩ := b8_run p2 (by decide) (by omega) a20 a21 a22 a27 mv2
  have x2u3 : (u3.getReg .x2).toNat = F := by rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), x0, bv_ofNat_toNat_of_lt (by omega)]

  have sd : SkSeedInMem u3 seed := SkSeedInMem.of_memEqOutside (ranges:=[(F,F+48)])
    (fun a h => (m3 a).trans ((m2 a).trans (initial a h))) hseed (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega)
  have C := coefs_run (mulCode .sign) (coefCode .sign) (by decide) u3 p3 seed 0 (pos/512) (lf/12) 0x6400#64 (by decide)
    (by have : htN 0 = 512 := rfl; unfold nGrps; omega) (Or.inr (Or.inr rfl)) (by unfold StackOK; rw [x2u3]; omega) sd b10 b11 b12 b13 ((r3 _ (by decide)).trans a14)

  unfold Work
  refine srun (((s0.trans s1).trans s2).trans s3) (m := 210000 + (10 + 58000 + 700)) (sbind C ?_ le_rfl) (by omega)
  rintro v1 co c1 ⟨⟨pv1, rv1, mv1⟩, hco, hlen, k1⟩
  rw [r3 _ (by decide), a1, ret_pP (by decide)] at pv1
  rw [stk, x2u3, show (0x6400#64 : Word).toNat = 0x6400 from rfl] at mv1
  have g21 : v1.getReg .x21 = BitVec.ofNat 64 (pos/512) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a21)
  have g22 : v1.getReg .x22 = BitVec.ofNat 64 (lf) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a22)
  have g27 : v1.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) := (rv1 _ (by decide)).trans ((r3 _ (by decide)).trans a27)
  have x2v1 : (v1.getReg .x2).toNat = F := by rw [rv1 _ (by decide), x2u3]
  have mvv1 := mv_keep (mv_keep (rs := []) mv2 (fun a _ => m3 a) (by simp)) mv1 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  obtain ⟨v2, s4, p4, c1x, c10, c11, c12, c13, c14, c15, c16, r4, m4⟩ := q3_run pv1 (by omega) g21 g22 g27 mvv1
  have x2v2 : (v2.getReg .x2).toNat = F := by rw [r4 _ (by decide), x2v1]
  have L := htLeaf_layout tree_entSG dbl_entSG v2 p4 0 (pos/512) (lf ^^^ 1) co [] 0x6400#64 0 (by decide) (lowRoute (by decide)) hxN (Or.inr (Or.inr rfl))
    (coef_frame (a := 0x6400) (rs := []) (fun a _ => m4 a) hco (by decide) (by simp)) (fun c => by simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]; decide)
    (Or.inl rfl) (by unfold StackOK; rw [x2v2]; omega) c10 c11 c12 c13 c14 c15 c16

  refine srun s4 (m:=58000+700) (sbind L ?_ le_rfl) (by omega)
  rintro v3 ⟨nd, mid⟩ c2 ⟨⟨pv3, rv3, mv3⟩, hn3, hm3, -, k2⟩
  rw [c1x, ret_pP (by decide)] at pv3
  simp only [if_true, stk, x2v2] at mv3
  have x2v3 : v3.getReg .x2 = BitVec.ofNat 64 F := by rw [rv3 _ (by decide), r4 _ (by decide), rv1 _ (by decide), r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), x0]
  have mvv3 := mv_keep (mv_keep (rs := []) mvv1 (fun a _ => m4 a) (by simp)) mv3 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  obtain ⟨v4, s5, p5, n5, r5, m5⟩ := q4_run pv3 hn3
  obtain ⟨v5, s6, p6, d1, d12, r6, m6⟩ := q5_run p5 ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27)))
    (mv_keep mvv3 m5 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega))
  have hn : InMerkle nd := hm3.inMerkle
  obtain ⟨v6, k, cy, hk, hcy, s7, p7, e10, e11, e12, r7, m7⟩ := Startup.divmod128_64_spec Sections.sign_CODE_divmod_128_64_at v5 p6 (nodeLo0 nd) (nodeLo1 nd)
    (htCarryT 0) (by decide) (by decide) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.1)) ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans hn3.2.1)) d12
  rw [d1, ret_pP (by decide)] at p7
  rw [node_val hn] at e12
  have q21 : v6.getReg .x21 = BitVec.ofNat 64 (pos/512) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g21))))
  have q22 : v6.getReg .x22 = BitVec.ofNat 64 (lf) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g22))))
  have q27 : v6.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * 0) :=
    (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans ((rv3 _ (by decide)).trans ((r4 _ (by decide)).trans g27))))
  have q2 : v6.getReg .x2 = BitVec.ofNat 64 F := (r7 _ (by decide)).trans ((r6 _ (by decide)).trans ((r5 _ (by decide)).trans x2v3))
  obtain ⟨v7, s8, p8, y5, o0, o8, o48, o56, o96, o104, r8, m8⟩ := q6_run (cr := (nd.toNat % htCarryT 0)) p7 (by omega) q21 q22 e12 q27
  have mvv7 := mv_keep (mv_keep (rs := []) (mv_keep mvv3 m5 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)) (fun a _ => (m7 a).trans (m6 a)) (by simp)) m8 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  obtain ⟨v8, s9, p9, o112, o120, o144, r9, m9⟩ := q7_run p8 y5 ((r8 _ (by decide)).trans q27) mvv7
  obtain ⟨v9, s10, p10, y2, y1, y20, y21, y22, y27, r10, m10⟩ := q8_run p9 hF8 (by omega) ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans q2))
  have x2v9N : (v9.getReg .x2).toNat = F + 48 := by rw [y2, bv_ofNat_toNat_of_lt (by omega)]
  -- memory
  have MW : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 152), (F - 160, F)] u1 v8 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m9 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m8 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m7, m6, m5 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), mv3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m4, mv1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m3, m2]
  have MS : MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x6400, 0x6728), (ADDR_UB, ADDR_UB + 152), (F - 160, F + 48)] s v9 :=
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m10, MW a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m0]
  have fF : ∀ k, k < 48 → v9.getMem (BitVec.ofNat 64 (F + k)) = u1.getMem (BitVec.ofNat 64 (F + k)) := fun k hk =>
    (m10 _).trans (fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega))
  have kU : ∀ i, i < 112 → v9.getMem (ubA i) = v7.getMem (ubA i) := fun i hi => by
    unfold ubA; exact (m10 _).trans (fr m9 (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega))
  have UB : UBFAt v9 (pos/512) (lf) (nd.toNat % htCarryT 0) (BitVec.ofNat 64 (RODATA_LO + 128 * 0)) :=
    ⟨(kU 0 (by decide)).trans o0, (kU 8 (by decide)).trans o8, (kU 48 (by decide)).trans o48, (kU 56 (by decide)).trans o56, (kU 96 (by decide)).trans o96,
      (kU 104 (by decide)).trans o104, (m10 _).trans o112, (m10 _).trans o120, (m10 _).trans o144⟩
  -- registers
  have RL : RegsPreserved Lc s v8 := by
    have e : ∀ {c : List Reg} {a b : MachineState}, RegsPreserved c a b → (∀ r ∈ c, r ∈ Lc) → RegsPreserved Lc a b := fun h hc => h.mono hc
    refine (e r0 (by decide)).trans ((e r1 (by decide)).trans ((e r2 (by decide)).trans ((e r3 (by decide)).trans ((e rv1 (by decide)).trans ((e r4 (by decide)).trans
      ((e rv3 (by decide)).trans ((e r5 (by decide)).trans ((e r6 (by decide)).trans ((e r7 (by decide)).trans ((e r8 (by decide)).trans (e r9 (by decide))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have RU : RegsPreserved callerClob s v9 := fun r hr => by
    by_cases hx : r ∈ [Reg.x2, .x20, .x21, .x22, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [y2, h2]
      · rw [y20, ← Nat.add_zero F, fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), w8, r0 _ (by decide)]
      · rw [y21, fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), w16, r0 _ (by decide)]
      · rw [y22, fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), w24, r0 _ (by decide)]
      · rw [y27, fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), w32, r0 _ (by decide)]
    · have hx' : r ∉ [Reg.x1, .x2, .x20, .x21, .x22, .x27] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rintro (rfl | h)
        · exact hr (by decide)
        · exact hx h
      rw [r10 r hx', RL r (by simp only [Lc, List.mem_append]; exact fun h => h.elim hr hx)]
  have MC : MemEqOutside [(4096, 4192), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 160, F), (4960, 4984), (ADDR_UB, ADDR_UB + 152)] v1 v8 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m9 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m8 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m7, m6, m5 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), mv3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m4]

  have node : NodeAt v9 ADDR_AUTH0 nd := by
    apply node_frame (a:=4960) (rs:=[(ADDR_UB,ADDR_UB+152)]) _ n5 (by decide) (by decide)
    intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m10,m9 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega),m8 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega),m7,m6]
  have cd := coef_frame (a:=0x6400) MC hco (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega)
  have ca := coef_frame (a:=0x6400) (t:=v9) (rs:=[]) (fun a _ => m10 a) cd (by decide) (by simp)
  refine sdone (((((s5.trans s6).trans s7).trans s8).trans s9).trans s10) ?_ (by omega)
  refine ⟨p10,?_,RU,?_,UB,node,hm3,ca,hlen,?_⟩
  · rw [y1,fr MW (by omega) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true];omega),w0,r0 _ (by decide)]
  · unfold ranges stk
    rw [←hF,show F+48-208=F-160 by omega] <;> exact MS
  · have b2 : htL 0 * (htW 0-1)+1+dblN 0 = 1115 := rfl
    rw [b2] at k2
    clear * - k1 k2 hcy
    unfold Cost at *
    simp only [ExecCost.add,Nat.mul_add,Nat.mul_zero]
    constructor
    · omega
    · exact ⟨by omega,by omega⟩

#print axioms work

end Alias29.Images.FieldTree.Pre
