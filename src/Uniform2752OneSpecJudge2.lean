import Uniform2752OfferPiecesFacts

/-! Statement and proofs; built by the lead before landing.

Repair of `OneSpecAll` and `PiecesGiveAll` (Uniform2752JudgeAllOffer, Uniform2752OfferPieces/Proof/Facts). The landed files are untouched.

**What was wrong.**
(a) `offR F pt` (Alias29JointOffer 170) has the six ranges `(pt, pt+16)`, `(UB+64, UB+96)`, `(UB+120, UB+128)`, `(0x1260, 0x1310)`, `(F-48, F)`, `(F+136, F+144)`. The decoder writes its output
at `RankFront.output = 0x4000` (`first l + second l ≤ 22` words, below `UB = 0x4900`), outside all of them, so `DecoderWindow frD` and `Covers (offR F pt) (frD F pt)` together say that the window of
`Done.frame` is inside `offR F pt`: false.
(b) `InvGives I` gives `RankFront.Loaded t` (the 192 words at `0xfeb300` and the bank at `0xfeb900`), but `OfferHyps` does not give `Loaded s`, so no `EntrySpec` can establish `I`.

**What is stated here** (every address, layout and cycle bound stays a parameter).
* `decWin := [(RankFront.output, RankFront.output + 8 * 22)]`, `offR' F pt := offR F pt ++ decWin`: the frame of an offer with the decoder window.
* `OfferHyps' := OfferHyps ∧ RankFront.Loaded s`; `EntrySpec'` is `EntrySpec` with `OfferHyps'`.
* `OneSpecJ'`: `OneSpecJ` (Uniform2752OneSpecJudge) with the extra hypothesis `RankFront.Loaded s` and the frame `MemEqOutside (offR' F pt) s t`. `OneSpecAll'` is `OneSpecJ'` at `judgeAll` and `witAll`.
* `pieces_give_all3`: the composition of `pieces_give_all'`, for `OneSpecAll'`, with `EntrySpec'`, the window hypothesis `DecoderWindow frD`, and `Covers (offR' F pt) (fr F pt)` for every piece including `frD`.
  Same proof as `pieces_give_all'` (Uniform2752OfferPiecesProof 115); `rankFits` (Uniform2752OfferPiecesFacts) discharges `RankFits`.

**What happens to `oneSpec_iff`.** `OneSpecJ'` is weaker than `OneSpecJ` (one more hypothesis, a wider frame), so only one direction holds: `oneSpecJ'_of_oneSpecJ : OneSpecJ .. A Wit → OneSpecJ' .. A Wit`, and with
`oneSpec_iff` `OneSpec → OneSpecJ' judgeOld witOld`. The reverse fails exactly when the code writes the window. The old `OneSpec` is therefore an instance of `OneSpecJ'` (the old proof `oneSpec_SG`, Alias29JointAccept 18,
for the old image, is unaffected).

**The consumer.** `u2Spec` (Alias29JointPhase 306) and `msUF_of` (Alias29JointFts 25) are about `U2Spec` and `MsUSpec`, whose frames are `u2R T` (Alias29JointOffer 252) and `uMem ++ ..` (Alias29JointContract 39, `MsUPost`).
Neither contains `[0x4000, 0x40b0)`. They hold for the old image, whose offers do not write there (`oneSpec_SG`). For an image whose offers decode into `RankFront.output`, the consumer needs `u2R` and `uMem` widened by `decWin`
(a `U2SpecJ'` and an `MsUSpec'`, not stated here: `U2SpecJ` of Uniform2752OneSpecJudge keeps `u2R T`). The six ranges of `offR` are used in the proofs of Alias29JointBlocks 117, Alias29JointJudge, Alias29JointLoop and
Alias29JointOne 57 to show that `UFix`, `Val` and the counter are not touched; the added window lies below `UB` and does not meet those words.

**Joint satisfiability.** (1) `window_covered`: `Covers (offR' F pt) decWin`; with `frD := fun _ _ => decWin`, `decoderWindow_dec : DecoderWindow (fun _ _ => decWin)` (by `first l + second l ≤ 22`, `window_bound`) and
the cover hypothesis hold together: this is what (a) broke. (2) The entry of an offer is run with `Loaded s` as a premise, and `I` is chosen with `RankFront.Loaded` in it, so `EntrySpec'` and `InvGives` are met by
code that keeps the loaded tables (no piece writes `0xfeb300`: the frames lie inside `offR' F pt`, which does not meet it). -/
set_option autoImplicit false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000

/-- The window that the decoder leaves free: `RankFront.output`, at most 22 words. -/
def decWin : List (Nat × Nat) :=
  [(_root_.Alias29.U2752.RankFront.output, _root_.Alias29.U2752.RankFront.output + 8 * 22)]

/-- The memory of an offer, with the decoder window. -/
def offR' (F pt : Nat) : List (Nat × Nat) := offR F pt ++ decWin

theorem covers_offR (F pt : Nat) : Covers (offR' F pt) (offR F pt) :=
  fun _ ha rng hr => ha rng (List.mem_append_left _ hr)

theorem window_covered (F pt : Nat) : Covers (offR' F pt) decWin :=
  fun _ ha rng hr => ha rng (List.mem_append_right _ hr)

theorem window_bound (l : Fin 4) :
    _root_.Alias29.U2752.SuffixBank.first l + _root_.Alias29.U2752.SuffixBank.second l ≤ 22 := by
  fin_cases l <;> decide

theorem decoderWindow_dec : DecoderWindow (fun _ _ => decWin) := by
  intro F pt l a ha rng hr
  have hl := window_bound l
  have h := ha (_root_.Alias29.U2752.RankFront.output, _root_.Alias29.U2752.RankFront.output + 8 * 22)
    (by simp [decWin])
  rw [List.mem_singleton] at hr
  subst hr
  dsimp only at h ⊢
  omega

/-- The hypotheses of an offer, with the loaded decoder tables. -/
def OfferHyps' (s : MachineState) (uo : Word) (U : Up) (F pt e n j : Nat) (v w : Node) : Prop :=
  OfferHyps s uo U F pt e n j v w ∧ _root_.Alias29.U2752.RankFront.Loaded s

/-- **Entry**, with `Loaded` among the premises. -/
def EntrySpec' (image : Image) (uo entry : Word) (ansA : Nat) (cyc : Nat) (I : Inv) (clob : List Reg)
    (fr : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), OfferHyps' s uo U F pt e n j v w →
    Amt image s (hQuery (msgQ U pt v w)) cyc fun t a κ m =>
      m = 1 ∧ κ ≤ cyc ∧ t.pc = entry ∧ AnsAt t ansA a ∧ I U pt n j w (s.getReg .x1) t ∧
        RegsPreserved clob s t ∧ MemEqOutside (fr F pt) s t

/-- **One offer** with the judge `A` and the witness `Wit` as parameters, the decoder tables loaded, and the frame with the decoder window. -/
def OneSpecJ' (image : Image) (uo hit fail : Word) (A : Up → Judge) (Wit : Up → MachineState → BitVec 256 → Prop) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), s.pc = uo → UpOK U → UFix U s → OC U pt s → (pt = UB + 16 ∨ pt = UB + 32) → ub s 136 = BitVec.ofNat 64 pt →
    s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → MS_TAB_END + 48 ≤ F → F + 144 ≤ U.m → s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 →
    s.getReg .x21 = BitVec.ofNat 64 e → e % 8 = 0 → 0x110000 ≤ e → e + 24 ≤ MS_TAB_END → Val s e w → Val s (fixA pt) v →
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) → n < 2 ^ 32 → ub s 120 = BitVec.ofNat 64 j → j < 2 ^ 32 →
    _root_.Alias29.U2752.RankFront.Loaded s →
    Amt image s (hQuery (msgQ U pt v w)) (48 + cW1) fun t a κ m => m = 1 ∧ RegsPreserved offClob s t ∧ MemEqOutside (offR' F pt) s t ∧
      if (A U).ok a = true then t.pc = hit ∧ Wit U t a ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w
      else if (A U).bad a = true then
        (if j = 0 then t.pc = fail
         else t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 (j - 1))
      else κ ≤ 48 ∧ t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 j

/-- One offer against the judge of the 2,752 rows, with the decoder window and the loaded tables. -/
def OneSpecAll' (image : Image) (uo hit fail : Word) : Prop :=
  OneSpecJ' image uo hit fail (fun U => _root_.Uniform2752.JudgeAll.judgeAll U.y U.cr) witAll

/-- The old statement implies the new one: one hypothesis less to use, a smaller frame to conclude. -/
theorem oneSpecJ'_of_oneSpecJ {image : Image} {uo hit fail : Word} {A : Up → Judge}
    {Wit : Up → MachineState → BitVec 256 → Prop} (h : OneSpecJ image uo hit fail A Wit) :
    OneSpecJ' image uo hit fail A Wit := by
  intro s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 _
  refine Amt.mono (h s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    le_rfl ?_
  intro t a κ m _ hq
  obtain ⟨hm, hr, hmem, hp⟩ := hq
  exact ⟨hm, hr, fun x hx => hmem x (fun rng hrng => hx rng (List.mem_append_left _ hrng)), hp⟩

theorem oneSpecJ'_of_oneSpec {image : Image} {uo hit fail : Word} (h : OneSpec image uo hit fail) :
    OneSpecJ' image uo hit fail judgeOld witOld :=
  oneSpecJ'_of_oneSpecJ (oneSpecJ_of_oneSpec h)

/-! ### The composition, with the repaired frame -/

/-- `PiecesGiveAll''` for `OneSpecAll'`: `EntrySpec'`, and the frames covered by `offR' F pt`. -/
def PiecesGiveAll3 : Prop :=
  ∀ (image : Image) (uo hit fail pCut pDec pScr pCopy pRef pRet : Word) (ansA dstA cntA : Nat) (I : Inv)
    (c0 cCC cSc cCp cRf cRt : Nat) (clob0 clobCC clobSc clobCp clobRf clobRt : List Reg)
    (fr0 frCC frSc frCp frRf frRt frD : Nat → Nat → List (Nat × Nat)),
    EntrySpec' image uo pCut ansA c0 I clob0 fr0 →
    CutCarrySpec image pCut pDec pRet ansA cCC I clobCC frCC →
    DecoderStep image pDec I →
    pDec + 292#64 = pScr →
    ScreenSpec image pScr pCopy pRef _root_.Alias29.U2752.RankFront.output cSc I clobSc frSc →
    CopySpec image pCopy hit _root_.Alias29.U2752.RankFront.output dstA cCp I clobCp frCp →
    RefuseSpec image pRef fail cntA cRf I clobRf frRf →
    ReturnSpec image pRet cRt I clobRt frRt →
    DigitsLink → InvGives I → DecoderWindow frD → DecoderKeeps' I →
    cntA = UB + 120 → dstA = 0x1260 →
    (∀ cl ∈ [clob0, clobCC, clobSc, clobCp, clobRf, clobRt, _root_.Alias29.U2752.SplitDecoder.clobber], ∀ r ∈ cl, r ∈ offClob) →
    (∀ F pt, (pt = UB + 16 ∨ pt = UB + 32) →
      ∀ fr ∈ [fr0, frCC, frSc, frCp, frRf, frRt, frD], Covers (offR' F pt) (fr F pt)) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cCp ≤ 48 + cW1) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cRf ≤ 48 + cW1) →
    c0 + cCC + cRt ≤ 48 →
    OneSpecAll' image uo hit fail

theorem pieces_give_all3 : PiecesGiveAll3 := by
  intro image uo hit fail pCut pDec pScr pCopy pRef pRet ansA dstA cntA I c0 cCC cSc cCp cRf cRt clob0 clobCC clobSc clobCp
    clobRf clobRt fr0 frCC frSc frCp frRf frRt frD hE hCC hDec hpc hSc hCp hRf hRt hLink hInv hWin hKeep hcnt hdst
    hclob hcov hb1 hb2 hb3
  have hDF := decoderFrame_of hWin
  unfold OneSpecAll' OneSpecJ'
  intro s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  have hyps : OfferHyps' s uo U F pt e n j v w :=
    ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, h21⟩
  have E := hE s U F pt e n j v w hyps
  have hy : U.y < 4 := h1.y.2
  have hc0 : c0 ≤ 48 + cW1 := by
    have := hb1 ⟨0, by decide⟩
    omega
  rw [← bind_pure (hQuery (msgQ U pt v w))]
  refine Amt.bind E hc0 ?_
  intro t a k m hk hP
  obtain ⟨hm, hkc, hpc0, hans, hI0, hR0, hM0⟩ := hP
  have hRP0 := rp_sub hR0 (hclob clob0 (by simp))
  have hME0 := me_cov hM0 (hcov F pt h4 fr0 (by simp))
  have hok_iff := judgeAll_ok_keys hy U.cr a
  have hbad_iff := judgeAll_bad_keys hy U.cr a
  obtain ⟨t1, ni1, k1, hk1, hs1, hr1, hm1, hI1, hans1, hcut, hmiss⟩ :=
    hCC t U F pt n j w (s.getReg .x1) a hpc0 h1 hI0 hans
  have hRP1 := rp_trans hRP0 (rp_sub hr1 (hclob clobCC (by simp)))
  have hME1 := me_trans hME0 (me_cov hm1 (hcov F pt h4 frCC (by simp)))
  by_cases hc : cutAll U.y U.cr a
  · obtain ⟨hpc1, hx23, hx5, hx6⟩ := hcut hc
    have hpos : 0 < _root_.Uniform2752.SignerTables.nHtx U.y := _root_.Uniform2752.JudgeAll.pos_of_cutoff hc.1
    obtain ⟨hz, hvalid⟩ := rankZ_toNat rankFits hy hpos
    obtain ⟨t2, hs2, hdone⟩ := hDec t1 U pt n j w (s.getReg .x1) hy (rankZ U.y a) hpc1 hI1
      (hInv U pt n j w (s.getReg .x1) t1 hI1).2.2.2.2.2 hx23 hvalid hx5 hx6
    have hI2 := hKeep t1 t2 U pt n j w (s.getReg .x1) ⟨U.y, hy⟩ (rankZ U.y a) hI1 hdone
    have hRP2 := rp_trans hRP1 (rp_sub hdone.regs (hclob _ (by simp)))
    have hME2 := me_trans hME1 (me_cov (hDF F pt t1 t2 ⟨U.y, hy⟩ (rankZ U.y a) hdone)
      (hcov F pt h4 frD (by simp)))
    obtain ⟨wd, hwd⟩ : ∃ wd, wd = _root_.Uniform2752.CountScreen.unrank
        (_root_.Uniform2752.CountScreen.layer U.y) (hWotsX a % _root_.Uniform2752.SignerTables.nHtx U.y) := ⟨_, rfl⟩
    have hdig : _root_.Alias29.U2752.SplitDecoder.digits t2 ⟨U.y, hy⟩ = wd := by
      rw [hwd]
      have := hdone.words
      rw [hz] at this
      exact this
    have hW2 := hLink t2 ⟨U.y, hy⟩ wd hdig
    have hpc2 : t2.pc = pScr := by rw [hdone.pc, hpc1, hpc]
    obtain ⟨t3, ni3, k3, hk3, hs3, hr3, hm3, hI3, hW3, hyes, hno⟩ := hSc t2 U F pt n j w (s.getReg .x1) wd hpc2 h1 hI2 hW2
    have hRP3 := rp_trans hRP2 (rp_sub hr3 (hclob clobSc (by simp)))
    have hME3 := me_trans hME2 (me_cov hm3 (hcov F pt h4 frSc (by simp)))
    by_cases hscr : screenedAll U.y a
    · have hscr' : (_root_.Uniform2752.CountScreen.layer U.y).Screened wd := by rw [hwd]; exact hscr
      have hpc3 : t3.pc = pCopy := hyes hscr'
      obtain ⟨t4, ni4, k4, hk4, hs4, hr4, hm4, hI4, hpc4, hW4⟩ := hCp t3 U F pt n j w (s.getReg .x1) wd hpc3 h1 hI3 hW3
      have hRP4 := rp_trans hRP3 (rp_sub hr4 (hclob clobCp (by simp)))
      have hME4 := me_trans hME3 (me_cov hm4 (hcov F pt h4 frCp (by simp)))
      have hprice := hdone.price
      refine amt_pure_steps (((hs1.trans hs2).trans hs3).trans hs4) le_rfl ?_ ?_
      · have := hb1 ⟨U.y, hy⟩
        omega
      · dsimp only
        have hok : (_root_.Uniform2752.JudgeAll.judgeAll U.y U.cr).ok a = true := hok_iff.mpr ⟨hc, hscr⟩
        rw [if_pos hok]
        obtain ⟨_, hx26, hval, _, _, _⟩ := hInv U pt n j w (s.getReg .x1) t4 hI4
        refine ⟨by omega, hRP4, hME4, hpc4, ?_, hx26, hval⟩
        unfold witAll WDigs
        intro c hcn
        have hh := hW4 c hcn
        rw [hdst, hwd] at hh
        rw [← ofNat_add_digits c]
        exact hh
    · have hno' : t3.pc = pRef := hno (fun h => hscr (by rw [hwd] at h; exact h))
      have hcnt3 : t3.getMem (BitVec.ofNat 64 cntA) = BitVec.ofNat 64 j := by
        have := (hInv U pt n j w (s.getReg .x1) t3 hI3).2.2.2.1
        rw [hcnt]
        exact this
      obtain ⟨t4, ni4, k4, hk4, hs4, hr4, hm4, hj0, hjn⟩ :=
        hRf t3 U F pt n j w (s.getReg .x1) hno' h1 hI3 h20 hcnt3
      have hRP4 := rp_trans hRP3 (rp_sub hr4 (hclob clobRf (by simp)))
      have hME4 := me_trans hME3 (me_cov hm4 (hcov F pt h4 frRf (by simp)))
      have hprice := hdone.price
      refine amt_pure_steps (((hs1.trans hs2).trans hs3).trans hs4) le_rfl ?_ ?_
      · have := hb2 ⟨U.y, hy⟩
        omega
      · dsimp only
        have hok : ¬ (_root_.Uniform2752.JudgeAll.judgeAll U.y U.cr).ok a = true :=
          fun h => hscr (hok_iff.mp h).2
        have hbad : (_root_.Uniform2752.JudgeAll.judgeAll U.y U.cr).bad a = true := hbad_iff.mpr ⟨hc, hscr⟩
        rw [if_neg hok, if_pos hbad]
        refine ⟨by omega, hRP4, hME4, ?_⟩
        by_cases hj : j = 0
        · rw [if_pos hj]
          exact (hj0 hj).1
        · rw [if_neg hj]
          obtain ⟨hpc4, hOC, hI4, hmem⟩ := hjn hj
          obtain ⟨_, hx26, _, _, _, _⟩ := hInv U pt n (j - 1) w (s.getReg .x1) t4 hI4
          refine ⟨hpc4, hOC, hx26, ?_⟩
          rw [hcnt] at hmem
          exact hmem
  · obtain ⟨t2, ni2, k2, hk2, hs2, hr2, hm2, hpc2, hOC2, hI2⟩ :=
      hRt t1 U F pt n j w (s.getReg .x1) (hmiss hc) h1 hI1
    have hRP2 := rp_trans hRP1 (rp_sub hr2 (hclob clobRt (by simp)))
    have hME2 := me_trans hME1 (me_cov hm2 (hcov F pt h4 frRt (by simp)))
    refine amt_pure_steps (hs1.trans hs2) le_rfl ?_ ?_
    · omega
    · dsimp only
      have hok : ¬ (_root_.Uniform2752.JudgeAll.judgeAll U.y U.cr).ok a = true :=
        fun h => hc (hok_iff.mp h).1
      have hbad : ¬ (_root_.Uniform2752.JudgeAll.judgeAll U.y U.cr).bad a = true :=
        fun h => hc (hbad_iff.mp h).1
      rw [if_neg hok, if_neg hbad]
      obtain ⟨_, hx26, _, hcnt2, _, _⟩ := hInv U pt n j w (s.getReg .x1) t2 hI2
      exact ⟨by omega, hRP2, hME2, by omega, hpc2, hOC2, hx26, hcnt2⟩

#print axioms window_bound
#print axioms decoderWindow_dec
#print axioms oneSpecJ'_of_oneSpec
#print axioms pieces_give_all3

end Alias29.Images.FieldTree.Sr.UO
