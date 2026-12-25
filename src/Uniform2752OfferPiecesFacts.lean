import Uniform2752OfferPiecesProof

/-! Statement and proofs; built by the lead before landing.

What can be discharged of the three additions of `PiecesGiveAll'` (Uniform2752OfferPiecesProof), with no code.

* `rankFits : RankFits`: `newNX l ≤ 2 ^ 112` for `l < 4`, by the literals of the census rows (`decide +kernel` at each layer).
* `DecoderWindow frD`: for every `F`, `pt` and layer `l`, the window `[RankFront.output, RankFront.output + 8 * (first l + second l))` that
  `SplitDecoder.Done` leaves free (`Done.frame`) is inside `frD F pt`, in the `Covers` form (outside `frD F pt` implies outside the window).
  `decoderFrame_of : DecoderWindow frD → DecoderFrame frD`.
* `pieces_give_all''`: `PiecesGiveAll'` with `RankFits` dropped and `DecoderFrame frD` replaced by `DecoderWindow frD`.

`DecoderKeeps' I` stays a hypothesis: it depends on what the invariant `I` is. -/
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

theorem rankFits : RankFits := by
  intro l hl
  interval_cases l <;> decide +kernel

/-- The window of `Done.frame` lies inside `frD F pt`. -/
def DecoderWindow (frD : Nat → Nat → List (Nat × Nat)) : Prop :=
  ∀ (F pt : Nat) (l : Fin 4),
    Covers (frD F pt) [(_root_.Alias29.U2752.RankFront.output,
      _root_.Alias29.U2752.RankFront.output +
        8 * (_root_.Alias29.U2752.SuffixBank.first l + _root_.Alias29.U2752.SuffixBank.second l))]

theorem decoderFrame_of {frD : Nat → Nat → List (Nat × Nat)} (h : DecoderWindow frD) : DecoderFrame frD := by
  intro F pt s t l z hd a ha
  have hw := h F pt l a ha (_root_.Alias29.U2752.RankFront.output,
    _root_.Alias29.U2752.RankFront.output +
      8 * (_root_.Alias29.U2752.SuffixBank.first l + _root_.Alias29.U2752.SuffixBank.second l)) (List.mem_singleton_self _)
  exact hd.frame a hw

/-- `PiecesGiveAll'` with `RankFits` and `DecoderFrame frD` replaced by `DecoderWindow frD`. -/
def PiecesGiveAll'' : Prop :=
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
    DigitsLink → InvGives I → DecoderWindow frD → DecoderKeeps' I →
    cntA = UB + 120 → dstA = 0x1260 →
    (∀ cl ∈ [clob0, clobCC, clobSc, clobCp, clobRf, clobRt, _root_.Alias29.U2752.SplitDecoder.clobber], ∀ r ∈ cl, r ∈ offClob) →
    (∀ F pt, (pt = UB + 16 ∨ pt = UB + 32) →
      ∀ fr ∈ [fr0, frCC, frSc, frCp, frRf, frRt, frD], Covers (offR F pt) (fr F pt)) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cCp ≤ 48 + cW1) →
    (∀ l : Fin 4, c0 + cCC + _root_.Alias29.U2752.SplitDecoder.allowance l + cSc + cRf ≤ 48 + cW1) →
    c0 + cCC + cRt ≤ 48 →
    OneSpecAll image uo hit fail


theorem pieces_give_all'' : PiecesGiveAll'' := by
  intro image uo hit fail pCut pDec pScr pCopy pRef pRet ansA dstA cntA I c0 cCC cSc cCp cRf cRt clob0 clobCC clobSc clobCp
    clobRf clobRt fr0 frCC frSc frCp frRf frRt frD hE hCC hDec hpc hSc hCp hRf hRt hLink hInv hWin hKeep hcnt hdst
    hclob hcov hb1 hb2 hb3
  exact pieces_give_all' image uo hit fail pCut pDec pScr pCopy pRef pRet ansA dstA cntA I c0 cCC cSc cCp cRf cRt clob0 clobCC
    clobSc clobCp clobRf clobRt fr0 frCC frSc frCp frRf frRt frD hE hCC hDec hpc hSc hCp hRf hRt hLink hInv
    (decoderFrame_of hWin) hKeep rankFits hcnt hdst hclob hcov hb1 hb2 hb3

#print axioms rankFits
#print axioms decoderFrame_of
#print axioms pieces_give_all''

end Alias29.Images.FieldTree.Sr.UO
