import Alias29JointLast
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire Alias29.Images.FieldTree.Sr
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z Alias29.Images.FieldTree.Sr.Top

set_option maxRecDepth 8000
open Alias29.Images.Tree (htHeight htN)

/-- The program in the sign image. -/
local notation "bS" => Sign.PC_CODE_ms_search
variable {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}
/-- `m1_pair` at the root, then `ms_far`, to `u1_offers` (`found_blk` with the registers that the offers need). -/
theorem foundU (J : GJ T U c β N k tl tr) {s : MachineState} (hpc : s.pc = ad bS 56) (hE : Env T s) {st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtJ T s 1 0) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k', m ≤ 17 ∧ k' ≤ 17 ∧ Steps Sign.image s m k' t ∧ t.pc = Sign.PC_CODE_u1_offers ∧ Env T t ∧ AtJ T t 1 0 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hT := J.g.ok
  have h0 := hT.tip0
  have g1 := J.g.nums
  obtain ⟨n, hA, -⟩ := hA
  have hs0 : CodeAt Sign.image (ad bS 0) CODE_ms_search := by simpa [ad] using srAtU.search
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := call_step (callAt (i := 0) hs0 56 573 0x015000ef#32 _ rfl rfl (by decide) (by decide)) s (by rw [hpc])
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := pair_spec srAtU hT t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k', hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_reloc l6 rfl (CodeAt.sub srAtU.search 57 2 (by decide)) t2 (by rw [p2, r1]; exact adad bS 56 1) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  have pc : (l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).pc = ad bS 67 := by
    rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off bS _ 0x1028#64 _ rfl
  generalize l6.res.st.toState t2 (l6.res.pc.eval t2 + (bS + BitVec.ofNat 64 (4 * 57) - 0x1000#64)) = v at *
  have e9 : v.getReg .x9 = BitVec.ofNat 64 T.tb := (K _ (by decide)).trans hA.1.2
  have eo : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  have fl : s.getMem (BitVec.ofNat 64 (T.tb + 24)) = 1#64 := (flagM hE).trans J.fl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v1, q1, m1⟩ := goF srAtU v pc (by rw [e9, eo]; exact ok (by omega) (by omega))
  rw [if_neg (by rw [e9, eo, M, fl]; decide)] at q1
  obtain ⟨v2, q2, p2', r2, m2⟩ := far_run 0 (by decide) v1 q1.pc
  have K' : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s v2 := fun r hr => (r2 r).trans ((q1.regs r fun h => hr (by revert h; cases r <;> decide)).trans (K r hr))
  have M' : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (M a))
  exact ⟨v2, 1 + m + 2 + 3 + 1, 1 + k' + 2 + 3 + 1, by omega, by omega, (((a1.trans a2).trans a3).trans q1.run).trans q2, p2', Env.out (rs := []) hE hT (fun q hq => K' q (by revert q; decide)) (fun a _ => M' a) (by simp) (by simp),
    ⟨n, ⟨⟨(K' _ (by decide)).trans hA.1.1, (K' _ (by decide)).trans hA.1.2⟩, (K' _ (by decide)).trans hA.2.1, (K' _ (by decide)).trans hA.2.2⟩, fun h => absurd rfl h⟩, K'.mono (by decide), M'⟩

/-- A round has no more pairs than a list has entries. -/
theorem wait_len {s : MachineState} {st n : Nat} {q : List (Nat × Nat)} (h : WaitAt T s 1 st q) (hq : ∀ p ∈ q, p.1 < n ∧ p.2 < n) : q.length ≤ n := by
  obtain ⟨e, ps, rfl, -, -, ch⟩ := h
  have sub : ps ⊆ List.range n := fun x hx => by
    have := hq _ (List.mem_map_of_mem hx)
    rw [List.mem_range]; split_ifs at this <;> [exact this.2; exact this.1]
  rw [List.length_map]
  simpa using (List.subperm_of_subset (chain_nodup ch) sub).length_le

/-- Own cycles of `tryP`. -/
def tryC (T : Tab) (tl tr : Tr) (l r : PSt) (f n j m : Nat) : Nat :=
  (Wk.wT 206 T tl 2 - 206 * tot l) + (Wk.wT 206 T tr 3 - 206 * tot r) + 85 * f + 70 * n + 10 * m + cWd * (j + 1) + (twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + 88 * tl.cap + 400)

theorem tryS (J : GJ T U c β N k tl tr) (h2 : U2Spec Sign.image bS Sign.PC_CODE_u2_root ufP) : ∀ (f n j : Nat) (h : HalfP) (s : MachineState), s.pc = ad bS 48 → Env T s → AtJ T s 1 0 → HalfOK T β N tl tr 1 0 [] h s → h.q = [] →
    UAt T U n j s → MarkZ s → Wf tl h.l → Wf tr h.r → Pd tl h.l → Pd tr h.r → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 → tl.cap + tr.cap < f + h.s →
    Amt Sign.image s (tryP c (accU (skipOK U.y) U.y U.cr) β tl tr k f n j h) (tryC T tl tr h.l h.r f n j (mH β h)) fun v y _ m => FinU T U tl tr s v y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n
  | 0, n, j, h, s, _, _, _, H, _, _, _, _, _, _, _, _, _, _, hf => by
    have := H.ll; have := H.lr; have := Even.capZ H.el; have := Even.capZ H.er; omega
  | f + 1, n, j, h, s, hpc, E, A, H, hq, u, mz, wl, wr, pl, pr, n1, n2, j2, hf => by
    have g1 := J.g.nums; have g2 := J.g.hp; have g3 := J.g.F; have g4 := J.h4
    have hT := J.g.ok
    have hB : UB = 0x4900 := rfl
    have hs : Tab.sa 1 = 0x110020 := rfl
    have hP : PutS Sign.image bS T := putS_all srAtU hT (read_spec srAtU hT)
    have hPr : PairS Sign.image bS T c := pairS_all srAtU hT
    have fc : tl.cap = tr.cap := J.f.2.2.2.2.1
    have fl := J.f.2.2.2.2.2.1
    have fr := J.f.2.2.2.2.2.2
    have zl := fz_le hT fl (by omega)
    have zr := fz_le hT fr (by omega)
    rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
    rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
    have ml := most_hard tl
    have mr := most_hard tr
    have t1 := tot_hard H.el
    have t2 := tot_hard H.er
    have x1 : 206 * tl.hardAt ≤ Wk.wT 206 T tl 2 := (TopE.hard_le tl 2).trans (Nat.le_add_right _ _)
    have x2 : 206 * tr.hardAt ≤ Wk.wT 206 T tr 3 := (TopE.hard_le tr 3).trans (Nat.le_add_right _ _)
    have G := fill_ok srAtU hT hP J.f (Z.next_spec srAtU hT hP hPr tl _ _ _ fl (by omega)) (Z.next_spec srAtU hT hP hPr tr _ _ _ fr (by omega)) (rd := 0) (es := []) (tl.cap + tr.cap) h (by omega) s hpc E A H
    have I1 := fill_wf (b := β) (next_wf c tl (k - 1) 0) (next_wf c tr (k - 1) 1) (tl.cap + tr.cap) h h ⟨wl, wr, le_rfl, le_rfl, by simp [hq]⟩
    have I2 := fill_pd (b := β) (n := N) (es := []) (next_pd c tl (k - 1) 0) (next_pd c tr (k - 1) 1) (tl.cap + tr.cap) h ⟨by rw [hq]; exact ⟨Nat.zero_le _, List.nodup_nil, by simp⟩, pl, pr⟩
    have I3 := fill_cnt (β := β) (next_es c tl (k - 1) 0) (next_es c tr (k - 1) 1) (tl.cap + tr.cap) h H.ll H.lr
    rw [tryP]
    unfold tryC
    generalize hX : cWd * (j + 1) = X
    refine Amt.bind (Top.Amt.inv (Top.Amt.inv (Top.Amt.inv G I1) I2) I3) (by simp only [have_tot, cJ]; omega) ?_
    rintro s1 ⟨ok, h'⟩ κ m hκ ⟨⟨⟨⟨I, H', c1, res⟩, i1⟩, i2⟩, i3⟩
    dsimp only at H' c1 res i1 i2 i3 ⊢
    rw [have_tot, have_tot, have_tot, have_tot] at c1
    have t1' := tot_hard H'.el
    have t2' := tot_hard H'.er
    have cm := i3.m
    rw [hq, List.length_nil, Nat.add_zero] at cm
    have R1 := I.keep.1
    have O1 : MemEqOutside (Wr T) s s1 := I.keep.2
    have k1 : ∀ x, (0x1060 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s1 x = gm s x := wr_keep J O1
    have u1 : UAt T U n j s1 := ⟨fixK J (fun x hx => k1 x (by omega)) u.fix, (k1 _ (by omega)).trans u.n, (k1 _ (by omega)).trans u.j, (k1 _ (by omega)).trans u.w, (k1 _ (by omega)).trans u.tb⟩
    have z1 : MarkZ s1 := mark_keep (fun x h1 h2 => chg_of I.same x (by have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega) (by have := hT.F; unfold Scr; omega) fun i a1 a2 _ ho => by
      have := own_rng hT a1 a2 ho; omega) mz
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, if_false] at res ⊢
      obtain ⟨c2, p1, q0⟩ := res
      rw [q0, List.length_nil, Nat.add_zero] at cm
      have bj := bud2 j
      rw [hX] at bj
      have S := restS J h2 p1 I.env H' u1 z1 i1.l i1.r i2.l i2.r n1 n2 j2
      rw [cm] at S
      unfold restC at S
      generalize 13800 * (j + 1) = Y at bj S
      refine S.mono (by dsimp only [cJ] at c2; omega) fun v y κ' m' _ ⟨F, x⟩ => ⟨F.of R1 (wr_RU O1), by omega⟩
    | true =>
      simp only [if_true] at res ⊢
      obtain ⟨c2, p1, q0, A1⟩ := res
      have ql : h'.q.length ≤ tl.cap := wait_len H'.lazy.2.2.1 fun p hp => by
        have := H'.lazy.2.2.2.2.1 p hp; have := Even.capZ H'.el; have := Even.capZ H'.er; omega
      have hs' := i3.lt hq q0
      obtain ⟨p, q, hpq⟩ := List.exists_cons_of_ne_nil q0
      obtain ⟨s2, mm, kk, b1, b2, b3, p2, E2, A2, R2, M2⟩ := foundU J p1 I.env A1 H'.lazy.2.1 (hpq ▸ H'.lazy.2.2.1)
      have H2 : HalfOK T β N tl tr 1 0 [] h' s2 := ⟨LazyAt.frameZ hT J.f le_rfl (fun _ _ _ _ _ => M2 _) H'.lazy, H'.ll, H'.lr, H'.el, H'.er⟩
      have u2 : UAt T U n j s2 := ⟨fixK J (fun x _ => M2 _) u1.fix, (M2 _).trans u1.n, (M2 _).trans u1.j, (M2 _).trans u1.w, (M2 _).trans u1.tb⟩
      have S := u1Spec s2 T U c β N k n j tl tr h' p2 hT J.g.tu J.f J.g.up J.g.F J.g.F2 J.g.tb J.g.hp J.ask E2 A2 H2 q0 u2 n1 n2 j2
      rw [hX] at S
      dsimp only [cJ] at c2
      refine Amt.go (Q := fun v y m' => FinU T U tl tr s v y ∧ m + m' + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n) (k1 := 17) b3 b1 b2 (by omega) (Amt.bind S (by omega) ?_)
      rintro s3 y κ3 m3 hκ3 ⟨r3, o3, sp3, n3, res⟩
      have R3 : RegsPreserved allClob s s3 := (R1.trans R2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
      have O3 : MemEqOutside (RU T) s s3 := ((wr_RU O1).trans fun a _ => M2 a).trans (u1_RU J o3)
      rcases y with (_ | ⟨p', a⟩) | ⟨n', j'⟩
      · obtain ⟨v, q, F⟩ := failS (U := U) (tl := tl) (tr := tr) res.1 sp3
        exact (Amt.steps (k1 := 2) (K := 0) q le_rfl le_rfl (Amt.pure ⟨F.of R3 O3, by omega⟩)).mono (by have := res.2; omega) fun _ _ _ _ _ h => h
      · obtain ⟨p3, E3, hp, la3, w3, tb3, e93, i1', i2', ⟨ds, d1, -, d3⟩, c3⟩ := res
        obtain ⟨v, n', k', z1, z2, z3, z4⟩ := accS J p3 ⟨E3, tb3, J.fl⟩ e93 la3 H'.el H'.er i1.l i1.r hp w3 i1' i2' d1 d3
        exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R3 O3, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
      · obtain ⟨p3, E3, A3, H3, u3, n1', nn, mq, jj, c3⟩ := res
        have z3 : MarkZ s3 := mark_keep (fun x h1 h2 => (out1 J.g o3 x (by omega)).trans (M2 _)) z1
        have S3 := tryS J h2 f n' j' { h' with q := [] } s3 p3 E3 A3 H3 rfl u3 z3 i1.l i1.r i2.l i2.r n1' (by omega) (by omega) (by dsimp only; omega)
        have eM : mH β { h' with q := [] } = mH β h + h'.q.length := cm
        rw [eM] at S3
        unfold tryC at S3
        have bj : cWd * (j' + 1) + cWd * (j - j') = X := by rw [← hX, ← mul_add]; congr 1; omega
        dsimp only at S3 ⊢
        generalize cWd * (j' + 1) = X1 at bj S3
        generalize cWd * (j - j') = X2 at bj c3
        refine S3.mono (by omega) fun v y κ' m' _ ⟨F, x⟩ => ⟨F.of R3 O3, by omega⟩


end Alias29.Images.FieldTree.Sr.UO

