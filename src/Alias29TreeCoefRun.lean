import Alias29TreeCoef
/- Adapted from 2756 Match/Machine/TreeLeafField and S2795/Machine helpers. -/
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open Alias29.Images.Tree (htN)
def Cost (c : ExecCost) (K B : Nat) : Prop := c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B ∧ c.calls = c.blocks
theorem coefs_run {image : Image} {b p : Word} (hM : CodeAt image b mulmodC) (hc : CodeAt image p coefsC) (hp : p = b + FIELD_coefs)
    (s : MachineState) (hpc : s.pc = p) (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hsp : StackOK s 80) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun image s (coefsM seed l tree g) 210000 (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 210000 13) := by
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 12 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 12 := by unfold grpLeaves; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save hc s hpc g (htN l) hg4 hH hsp ha2 ha3
  rw [show min 12 (htN l - 12 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init hc t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved s t2 := w1.frame hsp m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hR := ((cf_prf hc seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
    (M := 150000) (Q := fun t cs c => Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 209000 ∧ c.blocks ≤ 13 ∧ c.calls = c.blocks) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, g9, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h
      rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs hM hc hp (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3 p3 (by rw [g9]; congr 1; omega) ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL
    have w4 : Saved s t4 := (w2.frame hsp m3' (by simp)).frame hsp m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit hc s t4 p4 hsp (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    have hst := s4.trans s5
    refine ⟨_, _, t5, ?_, hst, ⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_, ?_⟩
    · interval_cases m <;> decide
    · intro r hr
      by_cases h : r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact v5 r h
      · rw [r5 r h, r4 r, r3 r, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      simp only at h1 h2 h3
      rw [m5, m4 a, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rw [hr]; exact h4
      all_goals rcases hr with rfl | rfl <;> simp only <;> omega
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD (2 * m + 1) _ i hi, Nat.zero_add, ← bv_ofNat_add, hA'] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4, m3', fL]
        · rfl
        all_goals
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, add_nat (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add]; interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] <;> omega
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add])
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  refine hR2.conseq (by omega) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5, h6⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

  · simp only [ExecCost.add]; omega

#print axioms coefs_run

end Alias29.Images.FieldTree
