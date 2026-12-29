import Uniform2752CoupledMiddle

/-! Physical menu §4.3 and the assembled §3.2 service (Uniform2754WorkerThreePhysicalMenu.md,
Uniform2754WorkerThreeDeepRead.md).

* `recorded`: the remaining Bₚ cells (a finite set `cells`).  An active cell gives its recorded
  word if prescribed and `none` otherwise.  An inactive cell is prescribed with its recorded
  full word.  It has no test.
* `fams3 = ![quarter, middle, recorded]`, and `coupled_full`: `Coupled` for the service whose
  `other` part is `gateOther fams3 bg`, with `InputEvent = DeepEvent ∨ OtherEvent`.
* `other_event_cases`: an `OtherEvent` is a first read with a quarter (§4.1) or middle (§4.2) hit.

Framed reads (the message family M) and ordinary addresses are answered by the background word
`bg q`.  For M this is the fixed fibre and option table of Lookup §§3–4, so it is a function of the
query alone.  `Background` asks that the table word equal it.

Named assumptions left: `Prescribed` and `BgForm` (M4); `GateDisj`, `TableWord` and `Background`
(M5a); the middle record properties `VarSel`, `FixedIn`, `ValOut` and `UniqueM` (M5c).  Also the
parameters' intended values: 𝒞 and its two projections, the actual zeros and labels, the record.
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

/-- The §4.3 data: the remaining cells, which are prescribed, and their words. -/
structure RData where
  cells : Finset Query
  Presc : Query → Prop
  W : Query → BitVec 256

variable (R : RData)

/-- The recorded family of §4.3. -/
def recorded : Family sz K where
  C := {q // q ∈ R.cells}
  fin := inferInstance
  decode q := @dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩) (fun _ => none)
  enc c := c.1
  dec_enc q c e := by
    change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at e
    split at e
    · cases e; rfl
    · cases e
  Presc c := R.Presc c.1
  word c := R.W c.1
  ans _ c _ := @ite _ (R.Presc c.1) (Classical.propDecidable _) (some (R.W c.1)) none
  Hit _ _ _ := False
  free_law _ c _ np := by
    show (@ite _ (R.Presc c.1) (Classical.propDecidable _) (some (R.W c.1)) none) = none
    rw [if_neg np]
  presc_law _ c _ ps a := by
    apply a
    show (@ite _ (R.Presc c.1) (Classical.propDecidable _) (some (R.W c.1)) none) = _
    rw [if_pos ps]

variable {V : Type} (Q : QData) (zavail : History sz → Loc → Bool) (M : MData V)
  (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M)

/-- The three §4 families. -/
def fams3 : Fin 3 → Family sz K :=
  ![quarter Q zavail, middle M hid vs fi vo un, recorded R]

variable (bg : Query → BitVec 256) (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ}
  (t : Raw sz Bool) (sk : SecretKey) (d : Tp n) (T : Query → BitVec 256)

/-- `Coupled` for the assembled §3.2 service. -/
theorem coupled_full (pg : Programs sz)
    (ho : Δ.other = gateOther (fams3 (K := K) R Q zavail M hid vs fi vo un) bg)
    (gd : GateDisj (fams3 (K := K) R Q zavail M hid vs fi vo un) Δ) (pr : Prescribed Δ T)
    (bf : BgForm Δ sk T) (tw : TableWord (fams3 (K := K) R Q zavail M hid vs fi vo un) T)
    (bk : Background (fams3 (K := K) R Q zavail M hid vs fi vo un) bg Δ sk T) :
    Coupled pg sk (destS (schema Δ) (N0 Δ (N1 (fams3 (K := K) R Q zavail M hid vs fi vo un))) t x sk T d)
      ((schema Δ).service d) t x
      (InputEvent Δ x t d (OtherEvent (fams3 (K := K) R Q zavail M hid vs fi vo un) Δ x t d)) n :=
  coupled_gate _ bg Δ x t sk d T pg ho gd pr bf tw bk

/-- An `OtherEvent` of the assembled service is a first read with a quarter or a middle hit. -/
theorem other_event_cases (i : ℕ)
    (e : OtherEvent (fams3 (K := K) R Q zavail M hid vs fi vo un) Δ x t d i) :
    ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      ((∃ r, Q.decode q = some r ∧ Q.Hit zavail es r) ∨
        (∃ r, M.decode q = some r ∧ M.Hit hid es r)) := by
  obtain ⟨q, k, es, rel, ⟨kk, c⟩, hz, cn, ga, hit⟩ := e
  refine ⟨q, k, es, rel, hz, cn, ?_⟩
  have dc := gateAt_some _ ga
  simp only at dc hit
  match kk, c, dc, hit with
  | ⟨0, _⟩, c, dc, hit => exact .inl ⟨c, dc, hit⟩
  | ⟨1, _⟩, c, dc, hit => exact .inr ⟨c, dc, hit⟩
  | ⟨2, _⟩, c, dc, hit => exact absurd hit id

#print axioms coupled_full
#print axioms other_event_cases
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
