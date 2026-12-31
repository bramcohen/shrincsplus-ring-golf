import Uniform2752LocalRows

/-! The local steps at the two owner rows and the owner root (Uniform2754WorkerThreeLowerDescent.md
§§2, 3.3, 4.1), on the quarter and middle families.

* `ident_of_tests`: a genuine output with no output test (a different packet with the reference
  output) gives the genuine packet.  This is the step used at every reached owner parent (§2).
* `root_start`: equality of owner-root packets gives both half endpoints, in order
  (`Root.unique`).
* `quarter_step` (§4.1): a genuine quarter pair (genuine ordered row-two inputs at an examined
  nonce, `Presc`) with no quarter input test (`QData.Hit`) has both row-two zeros available,
  and the family answers its prepared word.
* `middle_step` (§3.3): a genuine middle call (a matching candidate) with no middle test
  (`MData.Hit`) has every variable source available (not hidden), and under `UniqueM` the
  family answers the candidate's word.

Left to the application: that the verifier's calls are these first reads, and that availability
transports into the helper closure.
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

open Uniform2754.Calls.Wire (Ring Root)

theorem ident_of_tests {α : Type} (q qg : α) (ProjEq : Prop) (go : ProjEq)
    (no : ¬ (q ≠ qg ∧ ProjEq)) : q = qg := by
  by_contra d
  exact no ⟨d, go⟩

theorem root_start (r s : Root) (e : r.packet = s.packet) : r.x = s.x ∧ r.y = s.y := by
  have := Root.unique e
  subst this
  exact ⟨rfl, rfl⟩

theorem quarter_step (Q : QData) (zavail : History sz → Loc → Bool) (es : History sz) (r : Ring)
    (pr : Q.Presc r) (nh : ¬ Q.Hit zavail es r) :
    zavail es (Q.zeros r).1 = true ∧ zavail es (Q.zeros r).2 = true ∧
      Q.ans zavail es r = some (Q.W r) := by
  obtain ⟨px, py, -⟩ := id pr
  have a1 : zavail es (Q.zeros r).1 = true := by
    by_contra a
    exact nh (.inl ⟨by simpa using a, px⟩)
  have a2 : zavail es (Q.zeros r).2 = true := by
    by_contra a
    exact nh (.inr ⟨a1, by simpa using a, py⟩)
  refine ⟨a1, a2, ?_⟩
  unfold QData.ans
  rw [if_pos ⟨a1, a2⟩, if_pos pr]

theorem middle_step {V : Type} {M : MData V} {hid : History sz → V → Prop}
    (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) {es : History sz} {r : Ring}
    {c : List (Src V) × BitVec 256} (cm : c ∈ M.cands r) (hm : M.Match r c)
    (nh : ¬ M.Hit hid es r) : (∀ j, Src.var j ∈ c.1 → ¬ hid es j) := by
  intro j jm hj
  exact nh (skip_hit vs fi vo cm hm ⟨j, jm, hj⟩)

theorem middle_ans {V : Type} {M : MData V} {hid : History sz → V → Prop}
    (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M) {es : History sz} {r : Ring}
    {c : List (Src V) × BitVec 256} (cm : c ∈ M.cands r) (hm : M.Match r c)
    (nh : ¬ M.Hit hid es r) : M.ans hid es r = some c.2 := by
  have ns : ¬ Skipped hid es c := fun sk => nh (skip_hit vs fi vo cm hm sk)
  unfold MData.ans MData.pick
  cases f : (M.cands r).find? (fun c => @decide (M.Match r c ∧ ¬ Skipped hid es c)
    (Classical.propDecidable _)) with
  | none =>
    exfalso
    exact List.find?_eq_none.mp f c cm (@decide_eq_true _ (Classical.propDecidable _) ⟨hm, ns⟩)
  | some c' =>
    have pf := List.find?_some f
    have pc := @of_decide_eq_true _ (Classical.propDecidable _) pf
    have cm' := List.mem_of_find?_eq_some f
    rw [un r _ _ cm' cm pc.1 hm]
    rfl

#print axioms quarter_step
#print axioms middle_step
#print axioms middle_ans
#print axioms root_start
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
