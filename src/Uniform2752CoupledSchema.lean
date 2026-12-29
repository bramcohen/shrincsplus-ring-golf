import Uniform2752CoupledService

/-! Services of rule form: the generic part of the §3.2 service of
Uniform2754WorkerThreeDeepRead.md.

A `Schema` gives `grant`, `sign`, and a `rule` for answers, and none of them reads the tape.
`S.service d` answers `rule es q v`, or the tape word `d es.length` when the rule gives
`none`.  This is the §3.2 convention "return d(s)" at step `s = es.length`.

* `uses_schema`: `Uses S.service`.  This proves the named input `Uses` of
  `Uniform2752CoupledService` for every schema.
* `ans_eq`, `run_eq`, `real_eq`: under `FreeNone` (the rule gives `none` at every free address,
  for every history and every view `visible x rel`), `withTape S.service N0 d` and `S.service d`
  have the same public run and the same real walk.  This is the bridge to the x-oblivious
  service (`N0` may depend on `x`).
* `coupled_schema`: under `FreeNone` and `RuleOff`, `Coupled` holds for `S.service d` itself,
  with `h = destFull (sched ...) T d`.  `RuleOff` replaces `OffN`: at a common first read
  outside `N0`, not genuine and with no input event, the rule gives the table word `T q`.

Remaining assumptions, named: `FreeNone` and `RuleOff`.  Both are tape-free statements about
the rule, and are to be proved for the concrete §3.2 rule.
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

/-- A service in rule form.  Nothing here reads the tape. -/
structure Schema (sz : Sizes) (K : Type) where
  grant : History sz → Message → K × Coord → Bool
  sign : History sz → Message → View (K × Coord) → Option (Signature sz)
  rule : History sz → Query → View (K × Coord) → Option (BitVec 256)

/-- The tape word at step `es.length`, with a fixed default past the tape. -/
def tapeAt {n : ℕ} (d : Tp n) (es : History sz) : BitVec 256 :=
  if h : es.length < n then d ⟨es.length, h⟩ else 0

/-- The service of a schema at tape `d`. -/
def Schema.service {n : ℕ} (S : Schema sz K) (d : Tp n) : Service sz (K × Coord) where
  grant := S.grant
  sign := S.sign
  answer es q v := (S.rule es q v).getD (tapeAt d es)

variable {n : ℕ} (S : Schema sz K)

theorem uses_schema : Uses (n := n) S.service := by
  intro d₁ d₂ es a
  refine ⟨rfl, rfl, ?_⟩
  funext q v
  show (S.rule es q v).getD (tapeAt d₁ es) = (S.rule es q v).getD (tapeAt d₂ es)
  unfold tapeAt
  split
  · next hl => rw [a ⟨es.length, hl⟩ (le_refl _)]
  · rfl

variable (N0 : Finset Query) (t : Raw sz Bool) (x : K × Coord → Label) (sk : SecretKey)

/-- **Named assumption.**  The rule gives `none` at every free address, on every history and
every view of the labels `x`. -/
def FreeNone : Prop :=
  ∀ (es : History sz) (q : Query) (rel : K × Coord → Bool), q ∈ N0 →
    S.rule es q (PublicRun.visible x rel) = none

theorem ans_eq (fr : FreeNone S N0 x) (d : Tp n) (es : History sz) (q : Query)
    (rel : K × Coord → Bool) :
    (withTape S.service N0 d).answer es q (PublicRun.visible x rel) =
      (S.service d).answer es q (PublicRun.visible x rel) := by
  show (if h : q ∈ N0 ∧ es.length < n then d ⟨es.length, h.2⟩ else _) = _
  split
  · next hh =>
    show _ = (S.rule es q (PublicRun.visible x rel)).getD (tapeAt d es)
    rw [fr es q rel hh.1, Option.getD_none]
    unfold tapeAt
    rw [dif_pos hh.2]
  · rfl

theorem offer_eq (d : Tp n) : (withTape S.service N0 d).offer = (S.service d).offer := by
  funext z
  obtain ⟨r, es⟩ := z
  cases r <;> rfl

theorem merge_eq (d : Tp n) (z : RunState sz (K × Coord)) :
    ((withTape S.service N0 d).machine t).merge z = ((S.service d).machine t).merge z := by
  funext j
  show (z.2 j || (withTape S.service N0 d).offer z.1 j) = (z.2 j || (S.service d).offer z.1 j)
  rw [offer_eq]

theorem run_eq (fr : FreeNone S N0 x) (d : Tp n) :
    ∀ i, Run (withTape S.service N0 d) t x i = Run (S.service d) t x i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((withTape S.service N0 d).machine t).step x (Run (withTape S.service N0 d) t x i) =
      ((S.service d).machine t).step x (Run (S.service d) t x i)
    rw [ih]
    generalize Run (S.service d) t x i = z
    obtain ⟨⟨r, es⟩, rel⟩ := z
    cases r with
    | done a => rfl
    | sign m k => rfl
    | ask q k =>
      have ha := ans_eq S N0 x fr d es q (fun j => rel j || false)
      show ((k ((cached q es).getD ((withTape S.service N0 d).answer es q
            (PublicRun.visible x (fun j => rel j || false)))),
          Event.read q ((cached q es).getD ((withTape S.service N0 d).answer es q
            (PublicRun.visible x (fun j => rel j || false)))) :: es), fun j => rel j || false) =
        ((k ((cached q es).getD ((S.service d).answer es q
            (PublicRun.visible x (fun j => rel j || false)))),
          Event.read q ((cached q es).getD ((S.service d).answer es q
            (PublicRun.visible x (fun j => rel j || false)))) :: es), fun j => rel j || false)
      rw [ha]

theorem real_eq (pg : Programs sz) (h : Hash) (d : Tp n) :
    ∀ i, real pg sk h (withTape S.service N0 d) t i = real pg sk h (S.service d) t i := by
  intro i
  unfold real
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_step, walk_step, ih]
    unfold follow
    rw [offer_eq]

/-- **Named assumption** (Uniform2754WorkerThreeDeepRead.md §3.2, the rules off the free set).
At a common first read outside `N0` that is not genuine and has no input event, the rule gives
the table word. -/
def RuleOff (pg : Programs sz) (h : Hash) (T : Query → BitVec 256) (d : Tp n)
    (InputEvent : ℕ → Prop) : Prop :=
  ∀ i < n, real pg sk h (S.service d) t i = Run (S.service d) t x i →
    ∀ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run (S.service d) t x i = ((Raw.ask q k, es), rel) → cached q es = none →
      q ∉ N0 → ¬ Gen sk q → ¬ InputEvent i →
      S.rule es q (PublicRun.visible x rel) = some (T q)

/-- The coupled destination of a schema service. -/
abbrev destS (T : Query → BitVec 256) (d : Tp n) : Hash :=
  fun q => destFull (sched S.service N0 t x sk (uses_schema S)) T d q

theorem off_of_rule (fr : FreeNone S N0 x) (pg : Programs sz) (T : Query → BitVec 256)
    (d : Tp n) (InputEvent : ℕ → Prop)
    (ro : RuleOff S N0 t x sk pg (destS S N0 t x sk T d) T d InputEvent) :
    OffN S.service N0 t x sk pg (destS S N0 t x sk T d) T d InputEvent := by
  intro i hi ei q k es rel hz cn f g ne
  rw [real_eq, run_eq S N0 t x fr] at ei
  rw [run_eq S N0 t x fr] at hz ⊢
  have r := ro i hi ei q k es rel hz cn f g ne
  rw [hz]
  have of : (fun j => rel j || false) = rel := funext fun j => Bool.or_false _
  show (S.rule es q (PublicRun.visible x (fun j => rel j || false))).getD (tapeAt d es) = T q
  rw [of, r]
  rfl

theorem coupled_schema (fr : FreeNone S N0 x) (pg : Programs sz) (T : Query → BitVec 256)
    (d : Tp n) (InputEvent : ℕ → Prop)
    (ro : RuleOff S N0 t x sk pg (destS S N0 t x sk T d) T d InputEvent) :
    Coupled pg sk (destS S N0 t x sk T d) (S.service d) t x InputEvent n := by
  have c := coupled S.service N0 t x sk pg (uses_schema S) T d InputEvent
    (off_of_rule S N0 t x sk fr pg T d InputEvent ro)
  intro i hi ei q k es rel hz cn g ne
  have ei' : real pg sk (destS S N0 t x sk T d) (withTape S.service N0 d) t i =
      Run (withTape S.service N0 d) t x i := by
    rw [real_eq, run_eq S N0 t x fr]; exact ei
  have hz' : Run (withTape S.service N0 d) t x i = ((Raw.ask q k, es), rel) := by
    rw [run_eq S N0 t x fr]; exact hz
  have a := c i hi ei' q k es rel hz' cn g ne
  rw [ans_eq S N0 x fr, merge_eq, run_eq S N0 t x fr] at a
  exact a

#print axioms uses_schema
#print axioms run_eq
#print axioms coupled_schema
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
