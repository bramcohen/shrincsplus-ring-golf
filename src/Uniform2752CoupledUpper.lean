import Uniform2752CoupledTables

/-! The fourth family and the four-family service (ReaderMixture2752.md §4).

* `UData`: the upper cells (chain classes, upper tree and judge blocks, key classes) as a finite
  set of queries, with the chain predicate, the fixed part, the physical chain packet, the full
  replies `W`, the live-input availability `uavail`, and the submitted and actual live labels.
* `upper U pl`: the family.  At a nonchain cell it answers `W` on the fixed part and `none`
  elsewhere, with no hit.  At a chain cell it answers `none` when the live input is unavailable,
  and otherwise `W` exactly at the physical packet.  `Hit` is unavailability together with the
  submitted live operand equal to the actual live label.  `presc_law` uses `PhysLive` (the
  physical packet carries the correct live operand).
* `fams4 = ![quarter, middle, recorded, upper]`; `coupled_full4` is `coupled_gate` on it.
* `other_event_cases4`: an OtherEvent is a quarter, middle or upper hit at a first read.
* `gate_disj4`: `GateDisj` from `RecShape` and `UpShape` (every upper cell has the non-deep,
  non-form `Shape`).
* `tableword4`: `TableWord` from table-lookup words, as `tableword_canon`.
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

/-- The upper data of ReaderMixture §4 item 4. -/
structure UData (sz : Sizes) where
  cells : Finset Query
  chain : Query → Prop
  fixedP : Query → Prop
  phys : Query → Prop
  W : Query → BitVec 256
  uavail : History sz → Query → Bool
  liveOp : Query → Lab
  liveLab : Query → Lab

variable (U : UData sz)

def UData.Presc (q : Query) : Prop :=
  @ite _ (U.chain q) (Classical.propDecidable _) (U.phys q) (U.fixedP q)

def UData.ans (es : History sz) (q : Query) : Option (BitVec 256) :=
  @ite _ (U.chain q) (Classical.propDecidable _)
    (@ite _ (U.uavail es q = true) (Classical.propDecidable _)
      (@ite _ (U.phys q) (Classical.propDecidable _) (some (U.W q)) none) none)
    (@ite _ (U.fixedP q) (Classical.propDecidable _) (some (U.W q)) none)

def UData.Hit (es : History sz) (q : Query) : Prop :=
  U.chain q ∧ U.uavail es q = false ∧ U.liveOp q = U.liveLab q

/-- Select the operand of an upper chain call whose live input is unavailable. -/
def UData.request (es : History sz) (q : Query) : Option Lab :=
  if U.chain q ∧ U.uavail es q = false then some (U.liveOp q) else none

theorem UData.hit_iff_request (es : History sz) (q : Query) :
    U.Hit es q ↔ U.request es q = some (U.liveLab q) := by
  unfold UData.Hit UData.request
  constructor
  · rintro ⟨chain, unavailable, eq⟩
    rw [if_pos ⟨chain, unavailable⟩, eq]
  · intro hit
    by_cases live : U.chain q ∧ U.uavail es q = false
    · rw [if_pos live] at hit
      exact ⟨live.1, live.2, Option.some.inj hit⟩
    · rw [if_neg live] at hit
      contradiction

/-- **Named record property.**  The physical chain packet carries the correct live operand. -/
def PhysLive : Prop := ∀ q, U.chain q → U.phys q → U.liveOp q = U.liveLab q

/-- **Named record property.**  Every upper cell is neither a deep cell nor a form. -/
def UpShape : Prop := ∀ q ∈ U.cells, Shape q

/-- The upper family. -/
def upper (pl : PhysLive U) : Family sz K where
  C := {q // q ∈ U.cells}
  fin := inferInstance
  decode q := @dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩) (fun _ => none)
  enc c := c.1
  dec_enc q c e := by
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at e
    split at e
    · cases e; rfl
    · cases e
  Presc c := U.Presc c.1
  word c := U.W c.1
  ans es c _ := U.ans es c.1
  Hit es c _ := U.Hit es c.1
  free_law es c _ np := by
    show U.ans es c.1 = none
    unfold UData.Presc at np
    unfold UData.ans
    by_cases ch : U.chain c.1
    · rw [if_pos ch] at np ⊢
      split
      · rfl
      · rfl
    · rw [if_neg ch] at np ⊢
      rw [if_neg np]
  presc_law es c _ ps a := by
    change U.ans es c.1 ≠ some (U.W c.1) at a
    show U.Hit es c.1
    unfold UData.Presc at ps
    unfold UData.ans at a
    by_cases ch : U.chain c.1
    · rw [if_pos ch] at ps a
      refine ⟨ch, ?_, pl c.1 ch ps⟩
      by_contra av
      rw [if_pos (by simpa using av), if_pos ps] at a
      exact a rfl
    · rw [if_neg ch] at ps a
      rw [if_pos ps] at a
      exact absurd rfl a

variable {V : Type} (R : RData) (Q : QData) (zavail : History sz → Loc → Bool) (M : MData V)
  (hid : History sz → V → Prop) (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M)
  (pl : PhysLive U)

/-- The four §4 families. -/
def fams4 : Fin 4 → Family sz K :=
  ![quarter Q zavail, middle M hid vs fi vo un, recorded R, upper U pl]

variable (bg : Query → BitVec 256) (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ}
  (t : Raw sz Bool) (sk : SecretKey) (d : Tp n) (T : Query → BitVec 256)

/-- `Coupled` for the four-family service. -/
theorem coupled_full4 (pg : Programs sz)
    (ho : Δ.other = gateOther (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) bg)
    (gd : GateDisj (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ) (pr : Prescribed Δ T)
    (bf : BgForm Δ sk T) (tw : TableWord (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) T)
    (bk : Background (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) bg Δ sk T) :
    Coupled pg sk
      (destS (schema Δ) (N0 Δ (N1 (fams4 (K := K) U R Q zavail M hid vs fi vo un pl))) t x sk T d)
      ((schema Δ).service d) t x
      (InputEvent Δ x t d (OtherEvent (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ x t d)) n :=
  coupled_gate _ bg Δ x t sk d T pg ho gd pr bf tw bk

/-- An `OtherEvent` of the four-family service is a quarter, middle or upper hit. -/
theorem other_event_cases4 (i : ℕ)
    (e : OtherEvent (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ x t d i) :
    ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
      ((∃ r, Q.decode q = some r ∧ Q.Hit zavail es r) ∨
        (∃ r, M.decode q = some r ∧ M.Hit hid es r) ∨
        (q ∈ U.cells ∧ U.Hit es q)) := by
  obtain ⟨q, k, es, rel, ⟨kk, c⟩, hz, cn, ga, hit⟩ := e
  refine ⟨q, k, es, rel, hz, cn, ?_⟩
  have dc := gateAt_some _ ga
  simp only at dc hit
  match kk, c, dc, hit with
  | ⟨0, _⟩, c, dc, hit => exact .inl ⟨c, dc, hit⟩
  | ⟨1, _⟩, c, dc, hit => exact .inr (.inl ⟨c, dc, hit⟩)
  | ⟨2, _⟩, c, dc, hit => exact absurd hit id
  | ⟨3, _⟩, c, dc, hit =>
    have m : q ∈ U.cells ∧ q = c.1 := by
      change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
        (fun _ => none)) = some c at dc
      split at dc
      · next h => cases dc; exact ⟨h, rfl⟩
      · cases dc
    obtain ⟨mq, eq⟩ := m
    subst eq
    exact .inr (.inr ⟨mq, hit⟩)

theorem gate_disj4 (rs : RecShape R) (us : UpShape U) :
    GateDisj (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ := by
  intro q s e
  apply shape_disj Δ
  obtain ⟨kk, c⟩ := s
  have dc := gateAt_some _ e
  simp only at dc
  match kk, c, dc with
  | ⟨0, _⟩, c, dc => rw [Q.dec_enc q c dc]; exact ring_shape c
  | ⟨1, _⟩, c, dc => rw [M.dec_enc q c dc]; exact ring_shape c
  | ⟨2, _⟩, c, dc =>
    have m : q ∈ R.cells := by
      change (@dite _ (q ∈ R.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
        (fun _ => none)) = some c at dc
      split at dc
      · next h => exact h
      · cases dc
    exact rs q m
  | ⟨3, _⟩, c, dc =>
    have m : q ∈ U.cells := by
      change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
        (fun _ => none)) = some c at dc
      split at dc
      · next h => exact h
      · cases dc
    exact us q m

theorem tableword4 (hQ : ∀ r, Q.W r = T (ringQuery r)) (hR : ∀ q, R.W q = T q)
    (hU : ∀ q, U.W q = T q) (cw : CandWord M T) :
    TableWord (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) T := by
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
  | ⟨3, _⟩, c, dc, _ =>
    show T q = U.W c.1
    rw [hU]
    change (@dite _ (q ∈ U.cells) (Classical.propDecidable _) (fun h => some ⟨q, h⟩)
      (fun _ => none)) = some c at dc
    split at dc
    · cases dc; rfl
    · cases dc

#print axioms UData.hit_iff_request
#print axioms coupled_full4
#print axioms other_event_cases4
#print axioms gate_disj4
#print axioms tableword4
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
