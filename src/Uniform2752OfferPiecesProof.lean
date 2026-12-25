import Uniform2752OfferPieces
import StepsVerificationPaths

/-! Statement and proofs; built by the lead before landing.

`pieces_give_all'`: the composition of the piece specifications of `Uniform2752OfferPieces` gives `OneSpecAll`. `PiecesGiveAll` as it
stands on main is not provable; `PiecesGiveAll'` adds three things, and nothing else changes:

1. `DecoderFrame frD`: `PiecesGiveAll` has `DecoderKeeps I frD`, whose premise `MemEqOutside (frD F pt) t s` is about the decoder's end state, and
   nothing supplies it: `SplitDecoder.Done` gives a frame `Frame s t output (first l + second l)` that is not tied to `frD`. So the frame of the
   decoder, `MemEqOutside (frD F pt) s t` for every `Done s t l z`, is a hypothesis; with it the decoder's memory enters the composition like the
   other pieces' (`Covers (offR F pt) (frD F pt)`).
2. `DecoderKeeps' I`: the decoder keeps the invariant, from `I` at the start and `Done s t l z` (the old statement's frame premise is dropped, since
   `Done` is the premise).
3. `RankFits`: `nHtx l ≤ 2 ^ 112` for `l < 4`. The decoder's rank is a 112-bit value, `z = ofNat 112 (x % nHtx l)`; that `z.toNat = x % nHtx l`
   (so that the digits `unrank (layer l) z.toNat` are those of `witAll`) needs the rank to fit.

The refusal and miss paths, the `outcome_all` case split, the register and memory frames (clobber sets inside `offClob`, frames inside `offR F pt` by
`Covers`) and the budgets are as in `PiecesGiveAll`. Instruction counts follow from cycles by `Steps.le_cycles`. -/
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

/-- The decoder's frame, as a hypothesis. -/
def DecoderFrame (frD : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (F pt : Nat) (s t : MachineState) (l : Fin 4) (z : BitVec 112),
    _root_.Alias29.U2752.SplitDecoder.Done s t l z → MemEqOutside (frD F pt) s t

/-- The decoder keeps the invariant. -/
def DecoderKeeps' (I : Inv) : Prop :=
  ∀ (s t : MachineState) (U : Up) (pt n j : Nat) (w : Node) (ra : Word) (l : Fin 4) (z : BitVec 112),
    I U pt n j w ra s → _root_.Alias29.U2752.SplitDecoder.Done s t l z → I U pt n j w ra t

/-- The rank fits the decoder's 112 bits. -/
def RankFits : Prop := ∀ l : Nat, l < 4 → _root_.Uniform2752.CountScreen.newNX l ≤ 2 ^ 112

/-- `PiecesGiveAll` with the three additions of the header. -/
def PiecesGiveAll' : Prop :=
  ∀ (image : Image) (uo hit fail pCut pDec pScr pCopy pRef pRet : Word) (ansA dstA cntA : Nat) (I : Inv)
    (c0 cCC cSc cCp cRf cRt : Nat) (clob0 clobCC clobSc clobCp clobRf clobRt : List Reg)
    (fr0 frCC frSc frCp frRf frRt frD : Nat → Nat → List (Nat × Nat)),
    EntrySpec image uo pCut ansA c0 I clob0 fr0 →
    CutCarrySpec image pCut pDec pRet ansA cCC I clobCC frCC →
    DecoderStep image pDec I →
    pDec + 292#64 = pScr →
    ScreenSpec image pScr pCopy pRef _root_.Alias29.U2752.RankFront.output cSc I clobSc frSc →
    CopySpec image pCopy hit _root_.Alias29.U2752.RankFront.output dstA cCp I clobCp frCp →
    RefuseSpec image pRef fail cntA cRf I clobRf frRf →
    ReturnSpec image pRet cRt I clobRt frRt →
    DigitsLink → InvGives I → DecoderFrame frD → DecoderKeeps' I → RankFits →
    cntA = UB + 120 → dstA = 0x1260 →
    (∀ cl ∈ [clob0, clobCC, clobSc, clobCp, clobRf, clobRt, _root_.Alias29.U2752.SplitDecoder.clobber], ∀ r ∈ cl, r ∈ offClob) →
    (∀ F pt, (pt = UB + 16 ∨ pt = UB + 32) →
      ∀ fr ∈ [fr0, frCC, frSc, frCp, frRf, frRt, frD], Covers (offR F pt) (fr F pt)) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cCp ≤ 48 + cW1) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cRf ≤ 48 + cW1) →
    c0 + cCC + cRt ≤ 48 →
    OneSpecAll image uo hit fail

/-! ### Frames and budgets -/

theorem rp_sub {cl off : List Reg} {s t : MachineState} (h : RegsPreserved cl s t) (hs : ∀ r ∈ cl, r ∈ off) :
    RegsPreserved off s t := fun r hr => h r (fun h' => hr (hs r h'))

theorem rp_trans {off : List Reg} {s t u : MachineState} (h1 : RegsPreserved off s t) (h2 : RegsPreserved off t u) :
    RegsPreserved off s u := fun r hr => (h2 r hr).trans (h1 r hr)

theorem me_cov {off fr : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside fr s t) (hc : Covers off fr) :
    MemEqOutside off s t := fun a ha => h a (hc a ha)

theorem me_trans {off : List (Nat × Nat)} {s t u : MachineState} (h1 : MemEqOutside off s t) (h2 : MemEqOutside off t u) :
    MemEqOutside off s u := fun a ha => (h2 a ha).trans (h1 a ha)

/-- Steps, then the end: the postcondition at the end state with the cycles `k1` used, `k1` within the budget. -/
theorem amt_pure_steps {image : Image} {s t : MachineState} {α : Type} {a : α} {n cyc k1 K : Nat}
    {Q : MachineState → α → Nat → Nat → Prop} (hs : Steps image s n cyc t) (hc : cyc ≤ k1) (hk : k1 ≤ K)
    (hq : Q t a k1 0) : Amt image s (pure a) K Q := by
  have h := Amt.steps (i := (pure a : OracleComp HashSpec α)) (K := K - k1) (Q := Q) hs
    (le_trans (Steps.le_cycles hs) hc) hc (Amt.pure hq)
  have e : k1 + (K - k1) = K := by omega
  rwa [e] at h

theorem ofNat_add_digits (c : Nat) :
    BitVec.ofNat 64 (0x1260 + 8 * c) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
  unfold ADDR_WOTS_DIGS
  rw [BitVec.ofNat_add]

/-- The rank fits and the decoder's `z` is the rank. -/
theorem rankZ_toNat (hfit : RankFits) {l : Nat} (hl : l < 4) {a : BitVec 256}
    (hpos : 0 < _root_.Uniform2752.SignerTables.nHtx l) :
    (rankZ l a).toNat = hWotsX a % _root_.Uniform2752.SignerTables.nHtx l ∧
      (rankZ l a).toNat < _root_.Uniform2752.CountScreen.newNX l := by
  have hlt : hWotsX a % _root_.Uniform2752.SignerTables.nHtx l < _root_.Uniform2752.CountScreen.newNX l :=
    Nat.mod_lt _ hpos
  have hf := hfit l hl
  have e : (rankZ l a).toNat = hWotsX a % _root_.Uniform2752.SignerTables.nHtx l := by
    unfold rankZ
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hf)
  exact ⟨e, e ▸ hlt⟩

/-! ### The composition -/

theorem pieces_give_all' : PiecesGiveAll' := by
  intro image uo hit fail pCut pDec pScr pCopy pRef pRet ansA dstA cntA I c0 cCC cSc cCp cRf cRt clob0 clobCC clobSc clobCp
    clobRf clobRt fr0 frCC frSc frCp frRf frRt frD hE hCC hDec hpc hSc hCp hRf hRt hLink hInv hDF hKeep hFit hcnt hdst
    hclob hcov hb1 hb2 hb3
  unfold OneSpecAll OneSpecJ
  intro s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have hyps : OfferHyps s uo U F pt e n j v w :=
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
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
  · -- the cutoff and the carry hold: decoder, then the screen
    obtain ⟨hpc1, hx23, hx5, hx6⟩ := hcut hc
    have hpos : 0 < _root_.Uniform2752.SignerTables.nHtx U.y := _root_.Uniform2752.JudgeAll.pos_of_cutoff hc.1
    obtain ⟨hz, hvalid⟩ := rankZ_toNat hFit hy hpos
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
    · -- accepted
      have hscr' : (_root_.Uniform2752.CountScreen.layer U.y).Screened wd := by rw [hwd]; exact hscr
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
    · -- refused
      have hno' : t3.pc = pRef := hno (fun h => hscr (by rw [hwd] at h; exact h))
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
  · -- the cutoff or the carry fails: miss
    obtain ⟨t2, ni2, k2, hk2, hs2, hr2, hm2, hpc2, hOC2, hI2⟩ :=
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

#print axioms pieces_give_all'

end Alias29.Images.FieldTree.Sr.UO
