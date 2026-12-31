import Uniform2752CoupledUpper
import Uniform2752PlayerGuards

/-! The physical four-family gate of the reader (LeanRemaining2752.md row R7, ReaderMixture2752.md
§4), as one structure of physical facts and the `Coupled` statement it gives.

* `ReaderGate`: the deep rule on all sites (`AllSites`), the four families' data and record
  properties, the background and the pre-exchange table `T`, and the physical facts R7 asks for:
  - placement: `hD` (the placed deep word at the actual label of each decoded nonseed location),
    `hQ`, `hR`, `hU`, `cw` (the family words are table lookups);
  - disjointness: `rs`, `us` (recorded and upper cells have the non-deep, non-form shape);
  - unavailable live inputs: `pl` (`PhysLive`; the upper family skips on an unavailable live input
    and its hit is the live-operand test);
  - the installation: at a query that is neither a deep cell nor a family cell, `T = bg` off the
    installed addresses `Inst`, which are genuine forms;
  - the other rule: `Δ.other` is the four-family gate over `bg`.
* `coupledFour2752`: `Coupled` for the four-family service.  It follows from `coupled_full4` with
  `gate_disj4`, `tableword4` and `prescribed_canon`; `BgForm` and `Background` come from `hT`.
* The clock: `readerEvent E j` is the suffix event `E` read at reader time `j = 4 + i`.
  `reader_shift` and `reader_exists` move between the two indexings.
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

/-- The physical four-family gate. -/
structure ReaderGate (sz : Sizes) (K V : Type) where
  Δ : Deep sz K
  allSites : AllSites Δ
  Q : QData
  zavail : History sz → Loc → Bool
  M : MData V
  hid : History sz → V → Prop
  vs : VarSel M
  fi : FixedIn M
  vo : ValOut M
  un : UniqueM M
  R : RData
  U : UData sz
  pl : PhysLive U
  bg : Query → BitVec 256
  T : Query → BitVec 256
  sk : SecretKey
  ho : Δ.other = gateOther (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) bg
  hb : Δ.bg = bg
  rs : RecShape R
  us : UpShape U
  hD : ∀ l, kind Δ l ≠ .out → kind Δ l ≠ .seed → Δ.D l (Δ.U l) = T (deepQuery (l, gen Δ l))
  hQ : ∀ r, Q.W r = T (ringQuery r)
  hR : ∀ q, R.W q = T q
  hU : ∀ q, U.W q = T q
  cw : CandWord M T
  Inst : Query → Prop
  hT : ∀ q, deepAt Δ q = none →
    gateAt (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) q = none → ¬ Inst q → T q = bg q
  hI : ∀ q, Inst q → Gen sk q

variable {V : Type} (G : ReaderGate sz K V)

/-- The four families of the gate. -/
abbrev ReaderGate.fams : Fin 4 → Family sz K :=
  fams4 (K := K) G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl

/-- **R7.**  `Coupled` for the four-family reader service, through the tape length `n`. -/
theorem coupledFour2752 (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
    (pg : Programs sz) :
    Coupled pg G.sk (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk G.T d)
      ((schema G.Δ).service d) t x (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d)) n := by
  have gd := gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have bf : BgForm G.Δ G.sk G.T := by
    intro q dn f ng
    have gn : gateAt G.fams q = none := by
      cases e : gateAt G.fams q with
      | none => rfl
      | some s => exact absurd f (gd q s e).2
    rw [G.hb]
    exact G.hT q dn gn (fun i => ng (G.hI q i))
  have bk : Background G.fams G.bg G.Δ G.sk G.T :=
    fun q dn _ gn ng => G.hT q dn gn (fun i => ng (G.hI q i))
  exact coupled_full4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.bg G.Δ x t G.sk d
    G.T pg G.ho gd (prescribed_canon G.Δ G.T G.hD) bf
    (tableword4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.T G.hQ G.hR G.hU G.cw)
    bk

/-- The suffix event `E` at reader time `j`: suffix time `j - 4`, after the four initial reads. -/
def readerEvent (E : ℕ → Prop) (j : ℕ) : Prop := 4 ≤ j ∧ E (j - 4)

theorem reader_shift (E : ℕ → Prop) (i : ℕ) : readerEvent E (4 + i) ↔ E i := by
  unfold readerEvent
  rw [show 4 + i - 4 = i by omega]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem reader_exists (E : ℕ → Prop) (n : ℕ) :
    (∃ i < n, E i) ↔ ∃ j < 4 + n, readerEvent E j := by
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨4 + i, by omega, (reader_shift E i).mpr e⟩
  · rintro ⟨j, hj, hj4, e⟩
    exact ⟨j - 4, by omega, e⟩

#print axioms coupledFour2752
#print axioms reader_exists
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
