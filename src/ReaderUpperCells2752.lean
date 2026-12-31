import ReaderGridP2752

/-! Upper cells are gated by the upper family alone (VacuityAudit7_2752.md §2.3, piece 2, the part
independent of `PlaceLayers`).

Ring packets end in the byte 231 (`ring_low`), so a query whose low byte is not 231 is decoded
neither by the quarter nor by the middle family (`qdecode_none`, `mdecode_none`).  An upper cell
outside the recorded cells is then gated by family 3 and nothing else (`gateAt_upper`,
`gateAt_upper_fam`).  The quarter, middle and recorded premises of `tableword4_cells` never
constrain such a cell, and `TableWord` there is exactly the upper case `U.Presc q → T q = U.W q`
(`tableword_upper`).

The concrete `U` from `PlaceLayers.cls` and `cls_shape` (chain queries have `q.1 = 0` and low byte
0) wait for the `PlaceLayers` sources.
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

theorem qdecode_none (Q : QData) {q : Query} (h : q.2.toNat % 256 ≠ 231) : Q.decode q = none := by
  cases e : Q.decode q with
  | none => rfl
  | some r =>
    exfalso
    have hq := Q.dec_enc q r e
    subst hq
    rw [ringQuery_val] at h
    exact h (ring_low r)

theorem mdecode_none {V : Type} (M : MData V) {q : Query} (h : q.2.toNat % 256 ≠ 231) :
    M.decode q = none := by
  cases e : M.decode q with
  | none => rfl
  | some r =>
    exfalso
    have hq := M.dec_enc q r e
    subst hq
    rw [ringQuery_val] at h
    exact h (ring_low r)

section upper
variable (U : UData sz) {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool)
  (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M)
  (un : UniqueM M) (pl : PhysLive U)

theorem gateAt_upper_fam {q : Query} (hr : q ∉ R.cells) (h : q.2.toNat % 256 ≠ 231)
    (s : GCell (fams4 (K := K) U R Q zavail M hid vs fi vo un pl))
    (e : gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q = some s) : s.1 = 3 := by
  have dc := gateAt_some _ e
  obtain ⟨kk, c⟩ := s
  simp only at dc ⊢
  match kk, c, dc with
  | ⟨0, _⟩, c, dc =>
    have d : Q.decode q = some c := dc
    rw [qdecode_none Q h] at d
    cases d
  | ⟨1, _⟩, c, dc =>
    have d : M.decode q = some c := dc
    rw [mdecode_none M h] at d
    cases d
  | ⟨2, _⟩, c, dc =>
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at dc
    rw [dif_neg hr] at dc
    cases dc
  | ⟨3, _⟩, _, _ => rfl

theorem gateAt_upper {q : Query} (hu : q ∈ U.cells) :
    gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q ≠ none := by
  have d : (fams4 (K := K) U R Q zavail M hid vs fi vo un pl 3).decode q =
      some (⟨q, hu⟩ : {q // q ∈ U.cells}) := by
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some (⟨q, hu⟩ : {q // q ∈ U.cells})
    rw [dif_pos hu]
  intro e
  unfold gateAt at e
  split at e
  · cases e
  · next hn => exact hn ⟨3, _, d⟩

/-- At an upper cell outside the recorded cells, `TableWord` is the upper case. -/
theorem tableword_upper (T : Query → BitVec 256) {q : Query} (hu : q ∈ U.cells)
    (hr : q ∉ R.cells) (h : q.2.toNat % 256 ≠ 231)
    (tw : U.Presc q → T q = U.W q) :
    ∀ s, gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q = some s →
      (fams4 (K := K) U R Q zavail M hid vs fi vo un pl s.1).Presc s.2 →
      T q = (fams4 (K := K) U R Q zavail M hid vs fi vo un pl s.1).word s.2 := by
  intro s e ps
  have f3 := gateAt_upper_fam U R Q zavail M hid vs fi vo un pl hr h s e
  have dc := gateAt_some _ e
  obtain ⟨kk, c⟩ := s
  simp only at f3 dc ps ⊢
  subst f3
  change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
    (fun _ => none)) = some c at dc
  rw [dif_pos hu] at dc
  cases dc
  exact tw ps

end upper

#print axioms qdecode_none
#print axioms gateAt_upper_fam
#print axioms gateAt_upper
#print axioms tableword_upper
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
