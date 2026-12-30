import Uniform2752CoupledDisj

/-! `Prescribed` and `TableWord` by construction.

The prepared and recorded words are table lookups at their cells:
* `prescribed_canon`: if, at every decoded nonseed location `λ`, the placed word `Δ.D λ (U λ)` is
  the table word at the genuine cell of `λ`, then `Prescribed`.  Only the actual label `U λ` is
  constrained, so `D` may vary over the other labels of a fibre;
* `tableword_canon`: if the quarter words, the recorded words and the matching middle
  candidates' words are the table words at their cells, then `TableWord` for `fams3`.
These hold for every choice of the retained values `U`, the zeros `Z` and the record: the
coupling statement needs only that the rule reads the table at the prescribed cell.  The laws
of `U`, `Z` and the record enter only through the pricing of the input events.

Assumption left: `CandWord`, which says a matching middle candidate's word is the table word at
the query.  It holds when the record's prepared words are defined as table lookups.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)



variable {sz : Sizes} {K : Type}

open Uniform2754.Calls.Wire (Ring)

/-- The query of a deep cell. -/
def deepQuery (c : DCell) : Query := ⟨0, BitVec.ofNat _ (cellVal c)⟩

theorem prescribed_canon (Δ : Deep sz K) (T : Query → BitVec 256)
    (hD : ∀ l, kind Δ l ≠ .out → kind Δ l ≠ .seed →
      Δ.D l (Δ.U l) = T (deepQuery (l, gen Δ l))) : Prescribed Δ T := by
  intro q c e ns g
  obtain ⟨no, h0, hv⟩ := deepAt_some Δ e
  rw [hD c.1 no ns, query_eq h0 (Bottom.packet _ _ _ _ _ _).isLt hv]
  obtain ⟨l, o⟩ := c
  simp only at g
  subst g
  rfl

/-- **Named assumption.**  A matching middle candidate's word is the table word at the query. -/
def CandWord {V : Type} (M : MData V) (T : Query → BitVec 256) : Prop :=
  ∀ r c, c ∈ M.cands r → M.Match r c → c.2 = T (ringQuery r)

variable {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool) (M : MData V)
  (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M)

theorem tableword_canon (T : Query → BitVec 256) (hQ : ∀ r, Q.W r = T (ringQuery r))
    (hR : ∀ q, R.W q = T q) (cw : CandWord M T) :
    TableWord (fams3 (K := K) R Q zavail M hid vs fi vo un) T := by
  intro q s e ps
  obtain ⟨kk, c⟩ := s
  have dc := gateAt_some _ e
  simp only at dc ps ⊢
  match kk, c, dc, ps with
  | ⟨0, _⟩, c, dc, _ =>
    exact (congrArg T (Q.dec_enc q c dc)).trans (hQ c).symm
  | ⟨1, _⟩, c, dc, ps =>
    have p : M.Presc c := ps
    have w : T (ringQuery c) = M.word c := by
      unfold MData.word
      rw [dif_pos p]
      exact (cw c _ p.choose_spec.1 p.choose_spec.2).symm
    exact (congrArg T (M.dec_enc q c dc)).trans w
  | ⟨2, _⟩, c, dc, _ =>
    show T q = R.W c.1
    rw [hR]
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at dc
    split at dc
    · cases dc; rfl
    · cases dc

#print axioms prescribed_canon
#print axioms tableword_canon
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
