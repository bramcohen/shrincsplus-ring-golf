import ReaderMiddleGate2752

/-! The R7 cell premises as one placement identity.

The coupling conclusions `Prescribed`, `TableWord`, `BgForm` and `Background` only read the table
outside the free set.  Together they amount to `Place`:
* at a decoded nonseed deep cell at the genuine operand, `T` is the placed deep word;
* at a prescribed gated cell, `T` is the family word;
* at a non-deep, ungated, non-genuine query, `T` is the background word.

`coupledFour2752_place` gives `Coupled` for the four-family service from `Place` alone, in place
of the per-family premises `hD`, `hQ`, `cw`, `hR`, `hU`, `Inst`, `hT`, `hI`.

`placeT` is the canonical original table: placed deep and family words at prescribed cells, the
background off deep, gated and genuine queries, and an arbitrary word `Tf` (tape, free or installed)
elsewhere.  `place_placeT` proves `Place` for it by construction from `GateDisj`.  If R6 defines
the original table as `placeT`, every R7 cell premise holds by construction.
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

section place
variable {m : ℕ} (fams : Fin m → Family sz K) (Δ : Deep sz K) (bg : Query → BitVec 256)
  (sk : SecretKey)

/-- The placement identity at the non-free cells. -/
def Place (T : Query → BitVec 256) : Prop :=
  Prescribed Δ T ∧ TableWord fams T ∧
    ∀ q, deepAt Δ q = none → gateAt fams q = none → ¬ Gen sk q → T q = bg q

/-- The canonical original table. -/
def placeT (Tf : Query → BitVec 256) (q : Query) : BitVec 256 :=
  match deepAt Δ q with
  | some c => @ite _ (kind Δ c.1 ≠ .seed ∧ c.2 = gen Δ c.1) (Classical.propDecidable _)
      (Δ.D c.1 (Δ.U c.1)) (Tf q)
  | none => match gateAt fams q with
    | some s => @ite _ ((fams s.1).Presc s.2) (Classical.propDecidable _) ((fams s.1).word s.2) (Tf q)
    | none => @ite _ (Gen sk q) (Classical.propDecidable _) (Tf q) (bg q)

theorem place_placeT (gd : GateDisj fams Δ) (Tf : Query → BitVec 256) :
    Place fams Δ bg sk (placeT fams Δ bg sk Tf) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q c e ns g
    unfold placeT
    rw [e]
    exact if_pos ⟨ns, g⟩
  · intro q s e ps
    unfold placeT
    rw [(gd q s e).1, e]
    exact if_pos ps
  · intro q dn gn ng
    unfold placeT
    rw [dn, gn]
    exact if_neg ng

theorem bgForm_of_place (gd : GateDisj fams Δ) (hb : Δ.bg = bg) {T : Query → BitVec 256}
    (pl : Place fams Δ bg sk T) : BgForm Δ sk T := by
  intro q dn f ng
  have gn : gateAt fams q = none := by
    cases e : gateAt fams q with
    | none => rfl
    | some s => exact absurd f (gd q s e).2
  rw [hb]
  exact pl.2.2 q dn gn ng

theorem background_of_place {T : Query → BitVec 256} (pl : Place fams Δ bg sk T) :
    Background fams bg Δ sk T :=
  fun q dn _ gn ng => pl.2.2 q dn gn ng

end place

/-- The physical four-family gate with the placement identity. -/
structure ReaderGateP (sz : Sizes) (K V : Type) where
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
  place : Place (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ bg sk T

variable {V : Type} (G : ReaderGateP sz K V)

abbrev ReaderGateP.fams : Fin 4 → Family sz K :=
  fams4 (K := K) G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl

/-- **R7** from the placement identity. -/
theorem coupledFour2752_place (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)
    (pg : Programs sz) :
    Coupled pg G.sk (destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk G.T d)
      ((schema G.Δ).service d) t x (InputEvent G.Δ x t d (OtherEvent G.fams G.Δ x t d)) n := by
  have gd := gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  exact coupled_full4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.bg G.Δ x t G.sk d
    G.T pg G.ho gd G.place.1 (bgForm_of_place G.fams G.Δ G.bg G.sk gd G.hb G.place) G.place.2.1
    (background_of_place G.fams G.Δ G.bg G.sk G.place)

/-- The gate at the canonical original table needs no cell premise. -/
def ReaderGateP.ofPlaced (Δ : Deep sz K) (allSites : AllSites Δ) (Q : QData)
    (zavail : History sz → Loc → Bool) (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M)
    (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M) (R : RData) (U : UData sz) (pl : PhysLive U)
    (bg : Query → BitVec 256) (sk : SecretKey) (Tf : Query → BitVec 256)
    (ho : Δ.other = gateOther (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) bg)
    (hb : Δ.bg = bg) (rs : RecShape R) (us : UpShape U) : ReaderGateP sz K V where
  Δ := Δ
  allSites := allSites
  Q := Q
  zavail := zavail
  M := M
  hid := hid
  vs := vs
  fi := fi
  vo := vo
  un := un
  R := R
  U := U
  pl := pl
  bg := bg
  T := placeT (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ bg sk Tf
  sk := sk
  ho := ho
  hb := hb
  rs := rs
  us := us
  place := place_placeT _ Δ bg sk (gate_disj4 U R Q zavail M hid vs fi vo un pl Δ rs us) Tf

#print axioms place_placeT
#print axioms coupledFour2752_place
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
