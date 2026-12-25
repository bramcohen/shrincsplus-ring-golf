import Alias29HtsContext
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : Layout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C
/-- Leaf `i` of the ideal tree. -/
def leaf1M (l tree : Nat) (pre : Option Pre) (ds co : List Nat) (i : Nat) : OracleComp HashSpec (Node × List Node) :=
  match pre with
  | some p => if p.lf = i then pure (p.nd, []) else htLeafM l tree i co ds
  | none => htLeafM l tree i co ds

include hT

/-- Node of leaf `i` in registers: the known one, or a call of `ht_leaf`. -/
theorem getLeaf_spec (route : FullRoute image T l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = T.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun image t (leaf1M l tree pre ds co i) 58012 (fun u a c => u.pc = T.ht_tree + 0xcc#64 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧ InLeaf l a.1 ∧
      (opn = some i → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (a.2.getD c 0)) ∧ Cost c 74012 (htL l * (htW l - 1) + 2 + dblN l)) := by
  obtain ⟨S1, S2, S3, S4⟩ := C.still I.mem
  have hN := htN_bd C.hl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_spec hT t hpc I.regs
  by_cases hp : ∃ p, pre = some p ∧ p.lf = i
  · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := trE_spec hT t1 p1
    rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
    refine (SimRun.of_steps_val _ (a1.trans a2)).conseq (by decide) ?_
    rintro u a c ⟨rfl, rfl, rfl⟩ _
    obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
    exact ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩, r1.trans r2 (by decide) (by decide),
      fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp), cost_mono (cost_steps _ _) (by decide) (Nat.zero_le _)⟩
  · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
    have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
      unfold leaf1M
      cases pre with
      | none => rfl
      | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    have R1 := I.regs.keep r1 (by decide)
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_spec hT t1 p1 R1
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    -- where to save
    obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ Steps image t2 kk kk t3 ∧ t3.pc = T.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] t2 t3 ∧
        (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = BitVec.ofNat 64 sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
      by_cases ho : opn = some i
      · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
        obtain ⟨t3, h1, h2, h3, h4, h5⟩ := trG_spec hT t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 C.Mhi
        exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
      · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
        exact ⟨t2, 0, 0, by decide, Steps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_spec hT t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step hT.ht_tree_c1 t4 p4
    have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have hF := C.Flo; have hFh := C.Fhi; have hF8 := C.F8
    have hmb : MEMORY_BYTES = 16777216 := rfl
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
    have run := htLeaf_layout hT.layout hT.dbl t5 p5 l tree i co ds cb sv C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)) C.hds
      (by
        rw [hsv]
        by_cases ho : opn = some i
        · right
          exact ⟨if_pos ho, fun c hc => (M5 _).trans (S4 (by rw [ho]; simp) c hc)⟩
        · left; exact if_neg ho)
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans y13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    refine steps_run ((((a1.trans a2).trans a3).trans a4).trans a5) (run.conseq (m₂ := 58000) le_rfl ?_) (by omega)
    rintro u a c ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ _
    refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_,
      cost_mono (cost_add (cost_steps _ _) q7) (by omega) (by omega)⟩
    · rw [q3 b, M5]
      rngs at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by rw [stk, sp5]; exact hb.2.2.2.2⟩
      have hb3 := hb.2.2.2.1
      by_cases ho : opn = some i
      · rw [if_pos ho] at hb3 hsv
        rcases opR_bd C.hl opn with ⟨e, _⟩ | ⟨_, _, e, _⟩
        · rw [ho] at e; exact absurd e (by simp)
        · rw [e] at hb3; rw [hsv, if_neg hs0]; exact hb3
      · rw [if_neg ho] at hb3 hsv
        rw [if_pos hsv]; exact hb3
    · rw [if_pos ho] at hsv
      have := q6 (by rw [hsv]; exact hs0) c hc
      rwa [hsv, show slotA (1 + htChainOff l) + 32 * c = slotA (1 + htChainOff l + c) by simp only [slotA]; omega] at this

end

#print axioms getLeaf_spec
end Alias29.Images.FieldTree.Hts
