import Alias29TreeChain
import Alias29TreeFoldPost
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
private theorem fold_step {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 52)) (h : LoopSt s l tree lf c st (n + 1) x es) :
    SimRun image s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 23 fun t ans k =>
      LoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 25 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_reloc rfPreS (by rfl) (show CodeAt image _ rfPre by simpa [rfPre] using CodeAt.sub hc 52 7 (by decide)) s hpc (by
    simp only [Result.obligs, rfPreS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreS.res.st.toState s (rfPreS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hu
  have hupc : u.pc = b + BitVec.ofNat 64 (4 * 59) := by
    simp only [hu, SymState.toState_pc, rfPreS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine Pk.memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [rfPreS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRng s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch image u = some (.base .ECALL) := by rw [CodeAt.fetch_at hc 59 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
        rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hq
  refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post hc l tree lf c st n es ans hl hcA hcL hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hur .x5 (by decide), h.h5]) (by rw [writeHash_getReg, hur .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u10]) (by rw [writeHash_getReg, u11])
    (by rw [writeHash_getReg, u12]) (by rw [writeHash_getReg, hur .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hur .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hur .x15 (by decide), h.h15]) (by rw [writeHash_getReg, hur .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hur .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hur.trans ((writeHash_regsPreserved lpClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · refine ⟨?_, ?_, rfl⟩ <;> simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfPreS.res] <;> omega

private theorem fold_loop {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = b + BitVec.ofNat 64 (4 * if n = 0 then 75 else 52) → LoopSt s l tree lf c st n x es →
      SimRun image s (foldChainM l tree lf c es st n x) (23 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = b + BitVec.ofNat 64 (4 * 75) ∧ RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (25 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step hc l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-! ### `run_fold` -/

private theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem rf_head {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = b)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, Steps image s 5 5 u ∧ u.pc = b + BitVec.ofNat 64 (4 * if c < foldA l then 79 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat l hl
  have hst := symRun_reloc rfHeadS (by rfl) (show CodeAt image b rfHead by simpa [rfHead] using CodeAt.sub hc 0 5 (by decide)) s hpc (by simp [Result.obligs, rfHeadS.res, Oblig.all])
  have e5 := hdr_chain KIND_F_HT l lf c hcL
  have e6 := hdr_layer KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq b _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq b _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

/-- To word 28, with the pair blocks in place. -/
private theorem rf_pairs {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k + 43 ≤ foldC l c ∧ Steps image s k k u ∧ u.pc = b + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRng s u ∧ ∀ p < foldM l, PB u tree es p := by
  have hN := foNat l hl
  have hst := symRun_reloc rfSelS (by rfl) (show CodeAt image _ rfSel by simpa [rfSel] using CodeAt.sub hc 5 1 (by decide)) s hpc (by simp [Result.obligs, rfSelS.res, Oblig.all])
  set u := rfSelS.res.st.toState s (rfSelS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = b + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off b _ _ _ rfl
    have hst2 := symRun_reloc rfIniS (by rfl) (show CodeAt image _ rfIni by simpa [rfIni] using CodeAt.sub hc 6 5 (by decide)) u hupc (by simp [Result.obligs, rfIniS.res, Oblig.all])
    set v := rfIniS.res.st.toState u (rfIniS.res.pc.eval u + ((b + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop hc tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [foldC, if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [foldC, if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off b _ _ _ rfl

private theorem rfSet_ptr (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

theorem runFoldHigh_of {image : Image} {b : Word} (hc : CodeAt image b CODE_run_fold) : RunFoldHigh image b := by
  intro s l tree lf c st n x es hpc hl hcA hcL hst hes ha hE
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head hc s l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, k, hk, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs hc u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hE ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hE.mem i hi, by rw [hur .x24 (by decide)]; exact hE.hi⟩
    · exact fun p hp => PB.frame (hE p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRng s v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_reloc rfBeqS (by rfl) (show CodeAt image _ rfBeq by simpa [rfBeq] using CodeAt.sub hc 28 1 (by decide)) v hvpc (by simp [Result.obligs, rfBeqS.res, Oblig.all])
  set w := rfBeqS.res.st.toState v (rfBeqS.res.pc.eval v + ((b + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRng s w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off b _ _ _ rfl
    refine (SimRun.of_steps_val x (((hst1.trans hst2).trans hst3).trans (Steps.of_ret hc 78 rfl w hwpc))).conseq (by simp only [rfBeqS.res]; omega) ?_
    rintro t y k' ⟨rfl, rfl, rfl⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · refine ⟨?_, ?_, rfl⟩ <;> simp only [Cost, rfBeqS.res] <;> omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = b + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off b _ _ _ rfl
    have hst4 := symRun_reloc rfSetS (by rfl) (show CodeAt image _ rfSet by simpa [rfSet] using CodeAt.sub hc 29 23 (by decide)) w hwpc (by simp [Result.obligs, rfSetS.res, Oblig.all])
    set z := rfSetS.res.st.toState w (rfSetS.res.pc.eval w + ((b + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hL : LoopSt z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (hvb p hp) fun d _ => by rw [hzm, hwm]⟩ <;>
        simp only [hz, SymState.toState_getReg, rfSetS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · rfl
      · exact rfSet_ptr l c st hl hcA hcL (by omega)
      · rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · clear * - hl; interval_cases l <;> decide
      · rw [hsw .x16 (by decide), ha.n]
      · rw [hsw .x10 (by decide)]; exact ha.node.1
      · rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hrun := fold_loop hc l tree lf c es hl hcA hcL n st x z hst (by
      rw [if_neg h0]; simp only [hz, SymState.toState_pc, rfSetS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl) hL
    refine ((SimRun.steps_then (((hst1.trans hst2).trans hst3).trans hst4) hrun).then_steps_var (M := 4) (Q := fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldC l c + 25 * n) n) ?_).conseq
      (by simp only [rfBeqS.res, rfSetS.res]; omega) fun t a k hp _ => hp
    rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
    have hst5 := symRun_reloc rfFinS (by rfl) (show CodeAt image _ rfFin by simpa [rfFin] using CodeAt.sub hc 75 3 (by decide)) t tpc (by simp [Result.obligs, rfFinS.res, Oblig.all])
    set f := rfFinS.res.st.toState t (rfFinS.res.pc.eval t + ((b + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hf
    have hfpc : f.pc = b + BitVec.ofNat 64 (4 * 78) := by
      simp only [hf, SymState.toState_pc, rfFinS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
    have hfr : RegsPreserved [.x10, .x11, .x12] t f := SymState.regsPreserved rfl t _
    have hfm : ∀ a, f.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have hall : RegsPreserved leafClob s f :=
      ((hsw.trans hzr (c := leafClob) (by decide) (fun _ h => h)).trans tr (c := leafClob) (fun _ h => h) (by decide)).trans hfr (fun _ h => h) (by decide)
    refine ⟨4, 4, _, le_rfl, hst5.trans (Steps.of_ret hc 78 rfl f hfpc), ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [MachineState.getMem_setPC, hfm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.1
    · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinS.res, RegFile.get, E.eval]; exact tn.2.2
    · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact hall r hr
    · rw [MachineState.getMem_setPC, hfm, tm a ha, hzm, hmw a ha]
    · simp only [Cost, ExecCost.add, rfBeqS.res, rfSetS.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

/-- An ordinary chain. -/
theorem runFoldLow_of {image : Image} {b rc : Word} (h : FoldAt image b rc) : RunFoldLow image b := by
  intro s l tree lf c st n x hpc hl hcA hst ha
  have hN := foNat l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head h.fold s l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hcA] at hupc
  obtain ⟨v, hst2, hvpc, hvr, hvm⟩ := foldGo_of h u hupc
  have hsv : RegsPreserved [.x5, .x6, .x7] s v := fun r hr => by rw [hvr, hur r hr]
  have hrun := runChain_spec h.chain v hvpc KIND_F_HT l lf c tree st n false x hst (by rw [hsv .x10 (by decide)]; exact ha.node.1) (by rw [hsv .x11 (by decide)]; exact ha.node.2.1)
    (by rw [hsv .x12 (by decide)]; exact ha.node.2.2) (by rw [hsv .x13 (by decide), ha.hdr]) (by rw [hsv .x14 (by decide), ha.tree]) (by rw [hsv .x15 (by decide), ha.st])
    (by rw [hsv .x16 (by decide), ha.n]) (by rw [hsv .x17 (by decide), ha.z]; rfl)
  rw [chainIdeal_eq_htChainM] at hrun
  refine (SimRun.steps_then (hst1.trans hst2) hrun).conseq (by omega) ?_
  rintro t y _ ⟨k, ⟨tpc, t0, t1, t2, tr, tm, -, tcy, tb, tc⟩, -, rfl⟩ -
  refine ⟨⟨t0, t1, t2⟩, ⟨by rw [tpc, hsv .x1 (by decide)], hsv.trans tr (by decide) (by decide), fun a ha => by rw [tm a ha, hvm, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, tb, Nat.zero_add]
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at tcy
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega


#print axioms runFoldLow_of
#print axioms runFoldHigh_of

end Alias29.Images.FieldTree
