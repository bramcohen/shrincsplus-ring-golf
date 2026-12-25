import Alias29JointBijection
import Alias29JointCount
import Alias29JointFold
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme
theorem word_run (hun : UnrankSG) (s : MachineState) (hpc : s.pc = uwP 0) (U : Up) (F pt rk j : Nat) (hU : UpOK U) (fx : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : F % 8 = 0) (hF : MS_TAB_END + 48 ≤ F) (hF2 : F + 144 ≤ U.m) (h27 : s.getReg .x27 = BitVec.ofNat 64 UB) (hrk : rk < N_HTX U.y)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 rk) (h29 : s.getReg .x29 = BitVec.ofNat 64 (rk / 2 ^ 64)) (h136 : ub s 136 = BitVec.ofNat 64 pt) (h120 : ub s 120 = BitVec.ofNat 64 j) (hj : j < 2 ^ 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)) :
    ∃ t k c, k ≤ 13710 ∧ c ≤ 13710 ∧ Steps Sign.image s k c t ∧ RegsPreserved callerClob s t ∧ MemEqOutside (offR F pt) s t ∧
      if skipOK U.y (unrankWots U.y rk) = true then t.pc = Sign.PC_CODE_u_hit ∧ WDigs t (unrankWots U.y rk) (htL U.y) ∧ ∀ y, UB ≤ y → y < UB + 64 → t.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y)
      else if j = 0 then t.pc = ufP else t.pc = s.getReg .x1 &&& ~~~1#64 ∧ OC U pt t ∧ ub t 120 = BitVec.ofNat 64 (j - 1) := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := numU hy.2
  have eF : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have em : (BitVec.ofNat 64 U.m).toNat = U.m := bv_ofNat_toNat_of_lt (by omega)
  -- save `ra`, call `unrank_wots`
  obtain ⟨a, sa, pa, ra, ma⟩ := wA_run s hpc F h2 h8 (by omega)
  have ma' : MemEqOutside (offR F pt) s a := fun x hx => by
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [ma, if_neg]; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  have fa := fx.frame hU hp hF hF2 ma'
  obtain ⟨b, sb, pb, b1, b10, b11, b12, rb, mb⟩ := wB_run a pa ((ra _).trans h27)
  have b2 : b.getReg .x2 = BitVec.ofNat 64 F := ((rb _ (by decide)).trans (ra _)).trans h2
  have mb' : MemEqOutside (offR F pt) s b := fun x hx => (mb x).trans (ma' x hx)
  have fb := fx.frame hU hp hF hF2 mb'
  obtain ⟨c, kc, cc, hkc, hcc, sc, ⟨pc, rc, mc⟩, dc⟩ := hun b pb U.y rk (BitVec.ofNat 64 U.m) hy.2 hrk fb.mt (by omega) (by rw [b2]; omega) (by omega) fb.dp
    (by unfold StackOK; rw [b2]; omega) (b10.trans fa.m) (by rw [b11, ra, h28]) (by rw [b12, ra, h29])
  rw [b1, show uwP 5 &&& ~~~1#64 = uwP 5 by decide] at pc
  have mc' : MemEqOutside (offR F pt) b c := fun x hx => mc x (by
    simp only [offR, stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega)
  have msc : MemEqOutside (offR F pt) s c := fun x hx => (mc' x hx).trans (mb' x hx)
  have rsc : RegsPreserved callerClob s c := fun r hr => (rc r hr).trans ((rb.mono (c₂ := callerClob) (by decide) r hr).trans (ra r))
  have keep : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → c.getMem (BitVec.ofNat 64 n) = a.getMem (BitVec.ofNat 64 n) := fun n h0 h1 h2 => (mc _ (by
    rw [bv_ofNat_toNat_of_lt h0]; simp only [stk, b2, eF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)).trans (mb _)
  have fc := fx.frame hU hp hF hF2 msc
  obtain ⟨hlen, hlt, _⟩ := Bud.unrankWots_ok hy.2 hrk
  -- `fold_ok`
  obtain ⟨d, sd, pd, d1, d10, rd, md⟩ := wC_run c pc U.m ((rsc _ (by decide)).trans h27) fc.m (by omega) (by omega)
  obtain ⟨e, ke, hke, se, e10, pe, re, me⟩ := foldOk_SG d U.y (unrankWots U.y rk) pd hy.2 (by rw [d10, (metaU hy.2 fc.mt).L]) (fun i hi => (md _).trans (dc i hi))
    (fun i hi => by rw [← List.getElem_eq_getD (h := by omega)]; have := hlt _ (List.getElem_mem (l := unrankWots U.y rk) (n := i) (by omega)); omega)
  rw [d1, show uwP 8 &&& ~~~1#64 = uwP 8 by decide] at pe
  have rse : RegsPreserved callerClob s e := fun r hr => (re.mono (c₂ := callerClob) (by decide) r hr).trans ((rd.mono (c₂ := callerClob) (by decide) r hr).trans (rsc r hr))
  have mce : ∀ x, e.getMem x = c.getMem x := fun x => (me x).trans (md x)
  have fe := fx.frame hU hp hF hF2 (fun x hx => (mce x).trans (msc x hx))
  -- digits `w - 1`
  obtain ⟨f, sf, pf, f5, f6, f7, f28, rf, mf⟩ := wD_run e pe U.m ((rse _ (by decide)).trans h27) fe.m (by omega) (by omega)
  have mv := metaU hy.2 fe.mt
  obtain ⟨L, hL⟩ : ∃ L, htL U.y = L + 1 := ⟨htL U.y - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, htW U.y = W + 1 := ⟨htW U.y - 1, by omega⟩
  obtain ⟨g, kg, hkg, sg, pg, g28, rg, mg⟩ := ucnt_loop W (by omega) (unrankWots U.y rk) (by omega) (fun x hx => by have := hlt x hx; omega) L 0 0 f (by omega) le_rfl pf
    (fun i hi => by
      rw [mf, mce]; have := dc i (by omega)
      rwa [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1260 + 8 * i) from (BitVec.ofNat_add ..).symm] at this)
    f5 (by rw [f6, mv.L, hL]) (by rw [f7, mv.w, hW, ofN_dec]) f28
  rw [List.drop_zero, Nat.zero_add] at g28
  obtain ⟨h, sh, ph, rh, mh⟩ := wH_run g pg _ (lt_of_le_of_lt List.count_le_length (by omega)) (Fold.FoldOK U.y (unrankWots U.y rk)) g28 (by rw [rg _ (by decide), rf _ (by decide), e10])
  have rsh : RegsPreserved callerClob s h := fun r hr => by
    rw [rh.mono (c₂ := callerClob) (by decide) r hr, rg.mono (c₂ := callerClob) (by decide) r hr, rf.mono (c₂ := callerClob) (by decide) r hr, rse r hr]
  have mch : ∀ x, h.getMem x = c.getMem x := fun x => by rw [mh, mg, mf, mce]
  have msh : MemEqOutside (offR F pt) s h := fun x hx => (mch x).trans (msc x hx)
  have S := ((((((sa.trans sb).trans sc).trans sd).trans se).trans sf).trans sg).trans sh
  simp only [skip_eq hW, decide_eq_true_eq]
  by_cases ok : (unrankWots U.y rk).count W < 3 ∧ Fold.FoldOK U.y (unrankWots U.y rk)
  · rw [if_pos ok] at ph
    exact ⟨h, _, _, by omega, by omega, S, rsh, msh, by rw [if_pos ok]; exact ⟨ph, fun i hi => (mch _).trans (dc i hi), fun y y1 y2 => by
      rw [mch, keep y (by omega) (by omega) (by omega), ma, if_neg (ofN_ne (by omega) (by omega) (by omega))]⟩⟩
  rw [if_neg ok] at ph
  simp only [if_neg ok]
  have k1 : ∀ n, n < 2 ^ 64 → (n < 0x1260 ∨ 0x1310 ≤ n) → (n < F - 48 ∨ F ≤ n) → n ≠ F + 136 → h.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a1 a2 a3 a4 => by
    rw [mch, keep n a1 a2 a3, ma, if_neg (ofN_ne a1 (by omega) a4)]
  -- one refused word more
  obtain ⟨i, si, pi, i5, ri, mi⟩ := wI_run h ph j (by omega) ((rsh _ (by decide)).trans h27) ((k1 _ (by omega) (by omega) (by omega) (by omega)).trans h120)
  have rsi : RegsPreserved callerClob s i := fun r hr => (ri.mono (c₂ := callerClob) (by decide) r hr).trans (rsh r hr)
  by_cases j0 : j = 0
  · rw [if_pos j0] at pi
    exact ⟨i, _, _, by omega, by omega, S.trans si, rsi, fun x hx => (mi x).trans (msh x hx), by rw [if_pos j0]; exact pi⟩
  rw [if_neg j0] at pi
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, sl, pl, rl, ml⟩ := wJ_run i pi j' ((rsi _ (by decide)).trans h27) i5
  have rsl : RegsPreserved callerClob s l := fun r hr => (rl.mono (c₂ := callerClob) (by decide) r hr).trans (rsi r hr)
  have msl : MemEqOutside (offR F pt) s l := fun x hx => by
    rw [ml, if_neg, mi, msh x hx]
    simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; omega
  obtain ⟨n, sn, pn, n1, rn, mn⟩ := wK_run l pl F ((rsl _ (by decide)).trans h2) h8 (by omega)
  have n1' : n.getReg .x1 = s.getReg .x1 := by
    rw [n1, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, mch, keep _ (by omega) (by omega) (by omega), ma, if_pos rfl]
  have rsn : RegsPreserved callerClob s n := fun r hr => (rn.mono (c₂ := callerClob) (by decide) r hr).trans (rsl r hr)
  have msn : MemEqOutside (offR F pt) s n := fun x hx => (mn x).trans (msl x hx)
  obtain ⟨t, st, pt', ot, rt, mt⟩ := const_run n pn U pt hU ((rsn _ (by decide)).trans h27) (fx.frame hU hp hF hF2 msn)
    (by rw [ub, mn, ml, if_neg (ofN_ne (by omega) (by omega) (by omega)), mi, k1 _ (by omega) (by omega) (by omega) (by omega)]; exact h136)
  refine ⟨t, _, _, ?_, ?_, (((S.trans si).trans sl).trans sn).trans st, fun r hr => ?_, fun x hx => (mt x).trans (msn x hx), ?_⟩
  · omega
  · omega
  · by_cases r9 : r = .x9
    · rw [r9, ot.s1, h9]
    by_cases r23 : r = .x23
    · rw [r23, ot.s7, h23]
    exact (rt r (uc_sub r hr r9 r23)).trans (rsn r hr)
  · rw [if_neg j0]
    exact ⟨by rw [pt', n1'], ot, by rw [ub, mt, mn, ml, if_pos rfl, Nat.add_sub_cancel]⟩

/-! ### All together -/


end Alias29.Images.FieldTree.Sr.UO

