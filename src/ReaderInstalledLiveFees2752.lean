import ReaderInstalledDecode2752
import ReaderInstalledWalkGates2752
import ReaderLiveFees2752
import ReaderResidual2752
import Uniform2752ReaderDeepLaw
import Uniform2752ReaderMiddleSide

/-! # Concrete 8-kind R6 classifier, budget, and `fibre_hits`/`union_hits` family bounds
(`R.13.5.2`, `R.13.6.1–2`)

Checklist leaf: **`R.13.5.2`** (`ReaderInstalledLiveFees2752.r6_classifier_and_fibre_hits`,
census `4.4.1–6`):
* **Audit D6 (concrete R6 classifier)**: defines concrete `r6Kind` and `r6Row` on the actual
  serviced walk `(GD, B, ω)` and proves unconditionally (0 open premises):
  - `r6_kind_row` (every classified step takes `k.row`),
  - `r6_hJ` (`(J (states ...) : ℚ) ≤ liveJ (r6Kind B GD ω) (Q - 6)` with equality),
  - `r6_star_le` (`drawStars B ω.1 a' s' ≤ liveStar (r6Kind B GD ω) (Q - 6)` via `not_form_starQuery`),
  - `installed_budget` via `ReaderLiveFees2752.budget_of_kinds`,
  - `installed_hD0`, `installed_hM` (via `ind_hitMid_le_middleCount`), `installed_hA`, `installed_d0..j0`.
* **Audit D5 (`fibre_hits` and `union_hits` / `eD_of`)**: proves `eD_of_fibre_hits`,
  `eM_of_fibre_hits`, and `eA_of_fibre_hits` directly by applying `ReaderLiveFees2752.fibre_hits`
  and `ReaderLiveFees2752.eD_of` / `union_hits3` on the per-location partitions `e l : (Ω × Half × Half) ≃ C l × V l`
  (partition/count witnesses owned by `R.13.6.2`).
-/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Windows (floorQ)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

namespace LiveFees
open Uniform2754.Compiler.Tape.ReaderService.Account
  (hiddenRequest hiddenRequest_hit miss_position deepOperand deep_law InputLaw input_count UniformOn)
open Uniform2754.Compiler.Tape.ReaderService.SitePlan (deepPrice)

def deepInputKind (location : Loc) : LiveKind :=
  if location.2.1.val = 45 ∧ location.2.2.2.val = 35 then .low
  else if location.2.1.val = 45 ∧ location.2.2.2.val = 34 then .guard
  else .deep

theorem deepInputKind_charge {sz : Sizes} {K : Type} (Δ : Deep sz K)
    {c : DCell} {es : History sz} {location : Loc} {operand : Lab}
    (hit : miss Δ es c = some (location, operand)) :
    (deepInputKind location).charge = deepPrice c.1 := by
  have pos := (miss_position Δ hit).imp_left fun h => ⟨congrArg Subtype.val h.1, h.2⟩
  have low : (location.2.1.val = 45 ∧ location.2.2.2.val = 35) ↔
      (c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 34) := by omega
  have guard : (location.2.1.val = 45 ∧ location.2.2.2.val = 34) ↔
      (c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 33) := by omega
  simp only [deepInputKind, deepPrice, low, guard]
  split_ifs <;> rfl

def upperInputKind (q : Query) : LiveKind :=
  match _root_.Alias29.U2752.PacketClassifier.classifyQuery q with
  | .wotsChain _ _ _ _ step => if step = 0 then .upperS else .upperI
  | _ => .upperI

variable {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D)
    (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω})
    (Tf : {ω : Ω // B.usable ω} → Half → Half → Query → BitVec 256)

/-- Concrete 8-kind R6 classifier on the serviced walk `(GD, B, ω)` (`R.13.5.2`, audit D6). -/
def r6Kind (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Option LiveKind :=
  if hi : i < Q - 6 then
    let snaps := states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)
    if First (snaps ⟨i, hi⟩) then some .seed
    else if Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i then some .suffix
    else if HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.M ω) (GD.hid ω) i then some .middle
    else if DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i then some .deep
    else if HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.Q ω) (GD.zavail ω) i then some .low
    else if HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i then some .upperS
    else none
  else none

/-- Concrete policy row assigned by the R6 classifier (`R.13.5.2`, audit D6). -/
def r6Row (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Fin 14 :=
  match r6Kind B GD ω i with
  | some k => k.row
  | none => 0

/-- Select a priced opportunity from the current request and availability tests. -/
def opportunityKind (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Option LiveKind :=
  if hi : i < Q - 6 then
    match states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ with
    | some ((.ask q _, es), _) =>
      if q = starQuery then some .suffix
      else if frame q = none ∧ cached q es = none then
        if Form q then some .seed
        else
          match deepAt (GD.Δ ω) q with
          | some cell => (miss (GD.Δ ω) es cell).map fun input => deepInputKind input.1
          | none =>
            match (GD.Q ω).decode q with
            | some r => ((GD.Q ω).request (GD.zavail ω) es r).map fun _ => .deep
            | none =>
              match (GD.M ω).decode q with
              | some r => (hiddenRequest (GD.M ω) (GD.hid ω) es r).map fun _ => .middle
              | none =>
                if q ∈ (GD.U ω).cells then ((GD.U ω).request es q).map fun _ => upperInputKind q
                else none
      else none
    | _ => none
  else none

theorem opportunity_eligible_ask (ω : {ω : Ω // B.usable ω}) (i : ℕ) (k : LiveKind)
    (hit : opportunityKind B GD ω i = some k) :
    ∃ q es, Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      frame q = none ∧ (q = starQuery ∨ cached q es = none) := by
  by_cases hi : i < Q - 6
  · unfold opportunityKind at hit
    rw [dif_pos hi] at hit
    rw [show states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) from rfl] at hit
    generalize run : Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = z at hit
    obtain ⟨⟨action, es⟩, rel⟩ := z
    cases action with
    | done _ => simp at hit
    | sign _ _ => simp at hit
    | ask q next =>
        simp only at hit
        by_cases star : q = starQuery
        · have plain : frame q = none := by
            subst q
            apply Alias29.Shortage.Replay.plain
            rw [qLow_eq, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 65536)]
            have byte := padQ_low
            omega
          exact ⟨q, es, ⟨next, rel, run⟩, plain, .inl star⟩
        · rw [if_neg star] at hit
          by_cases eligible : frame q = none ∧ cached q es = none
          · exact ⟨q, es, ⟨next, rel, run⟩, eligible.1, .inr eligible.2⟩
          · rw [if_neg eligible] at hit
            contradiction
  · simp [opportunityKind, hi] at hit

def opportunityRow (ω : {ω : Ω // B.usable ω}) (i : ℕ) : Fin 14 :=
  ((opportunityKind B GD ω i).map LiveKind.row).getD 0

theorem opportunity_budget (ω : {ω : Ω // B.usable ω}) :
    let kind := opportunityKind B GD ω
    floorQ * liveJ kind (Q - 6) + liveH0 kind (Q - 6) + readerGamma' * liveZ kind (Q - 6) +
      liveHu kind (Q - 6) + floorQ * liveStar kind (Q - 6) ≤ rowFee (opportunityRow B GD ω) (Q - 6) := by
  refine budget_of_kinds (opportunityKind B GD ω) (opportunityRow B GD ω) (Q - 6) ?_
  intro i _ k hk
  simp [opportunityRow, hk]

/-- Compare the analytic rows to the fees of a walk paying for the same eligible asks. -/
theorem opportunity_rowFee_le (ω : {ω : Ω // B.usable ω}) (fee : ℕ → ℚ)
    (nonneg : ∀ i < Q - 6, 0 ≤ fee i)
    (paid : ∀ i < Q - 6, ∀ q es,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es →
      frame q = none → (q = starQuery ∨ cached q es = none) → floorQ ≤ fee i) :
    rowFee (opportunityRow B GD ω) (Q - 6) ≤ ∑ i ∈ range (Q - 6), fee i := by
  unfold rowFee
  refine sum_le_sum fun i mem => ?_
  have hi := mem_range.mp mem
  cases hk : opportunityKind B GD ω i with
  | none =>
      rw [show opportunityRow B GD ω i = 0 by simp [opportunityRow, hk]]
      change (0 : ℚ) ≤ fee i
      exact nonneg i hi
  | some k =>
      rw [show opportunityRow B GD ω i = k.row by simp [opportunityRow, hk]]
      obtain ⟨q, es, ask, plain, eligible⟩ := opportunity_eligible_ask B GD ω i k hk
      have bound : (actionTable2752 k.row).fee ≤ floorQ := by cases k <;> decide +kernel
      exact bound.trans (paid i hi q es ask plain eligible)

/-- Every classified step takes `k.row`. Unconditional (0 open premises). -/
theorem r6_kind_row (ω : {ω : Ω // B.usable ω}) (i : ℕ) (_hi : i < Q - 6) (k : LiveKind)
    (hk : r6Kind B GD ω i = some k) : r6Row B GD ω i = k.row := by
  unfold r6Row
  rw [hk]

/-- `starQuery = ⟨0, 255⟩` has low byte `255` and therefore cannot satisfy `Form` (which requires
low byte in `{1, 2, 231}`). Unconditional. -/
theorem not_form_starQuery (ω : {ω : Ω // B.usable ω}) : ¬ Form starQuery := by
  have hlow : starQuery.2.toNat % 256 = 255 := padQ_low
  exact (shape_disj (GD.Δ ω) (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))).2

/-- A `Star` step cannot simultaneously be a `First` (`Form`) read. Unconditional. -/
theorem not_first_of_star (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (hstar : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) :
    ¬ First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩) := by
  obtain ⟨es, k, rel, hrun⟩ := hstar
  intro hf
  have hsnap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask starQuery k, es), rel) := by
    change some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) = _
    rw [hrun]
  rw [hsnap] at hf
  exact not_form_starQuery B GD ω hf.1

private theorem opportunity_of_first (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (first : First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩)) :
    opportunityKind B GD ω i = some .seed := by
  unfold opportunityKind
  rw [dif_pos hi]
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) := rfl
  rw [snap] at first ⊢
  generalize Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = z at first ⊢
  obtain ⟨⟨action, es⟩, rel⟩ := z
  cases action with
  | done _ => exact False.elim first
  | sign _ _ => exact False.elim first
  | ask q _ =>
      change Form q ∧ cached q es = none at first
      have ordinary : q ≠ starQuery := fun eq => not_form_starQuery B GD ω (eq ▸ first.1)
      simp [ordinary, unframed first.1, first.1, first.2]

private theorem opportunity_of_star (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (star : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i) :
    opportunityKind B GD ω i = some .suffix := by
  obtain ⟨es, k, rel, run⟩ := star
  unfold opportunityKind
  rw [dif_pos hi]
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask starQuery k, es), rel) := congrArg some run
  rw [snap] <;> simp

private theorem eligible_of_byte {q : Query} (byte : q.2.toNat % 256 = 231) :
    q ≠ starQuery ∧ frame q = none := by
  constructor
  · intro eq
    rw [eq, padQ_low] at byte
    omega
  · apply Alias29.Shortage.Replay.plain
    rw [qLow_eq, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 65536), byte]
    decide

theorem opportunity_of_middle_request (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (separate : ∀ q, (GD.Q ω).decode q = none ∨ (GD.M ω).decode q = none)
    {q es r j y}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : (GD.M ω).decode q = some r)
    (request : hiddenRequest (GD.M ω) (GD.hid ω) es r = some (j, y)) :
    opportunityKind B GD ω i = some .middle := by
  obtain ⟨k, rel, run⟩ := ask
  have enc := (GD.M ω).dec_enc q r decoded
  have shape : Shape q := by rw [enc]; exact ring_shape r
  obtain ⟨no_deep, no_form⟩ := shape_disj (GD.Δ ω) shape
  have byte : q.2.toNat % 256 = 231 := by
    rw [enc]
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low]
  obtain ⟨ordinary, plain⟩ := eligible_of_byte byte
  have no_quarter := (separate q).resolve_right (by simp [decoded])
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask q k, es), rel) := congrArg some run
  unfold opportunityKind
  rw [dif_pos hi, snap] <;> simp [ordinary, plain, fresh, no_form, no_deep, no_quarter, decoded, request]

theorem opportunity_of_middle (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (separate : ∀ q, (GD.Q ω).decode q = none ∨ (GD.M ω).decode q = none)
    (hit : HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.M ω) (GD.hid ω) i) :
    opportunityKind B GD ω i = some .middle := by
  obtain ⟨q, k, es, rel, r, run, fresh, decoded, middle⟩ := hit
  obtain ⟨j, request⟩ := hiddenRequest_hit (GD.M ω) (GD.hid ω) es r middle
  exact opportunity_of_middle_request B GD ω hi separate ⟨k, rel, run⟩ fresh decoded request

theorem opportunity_of_deep_request (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q : Query} {es : History images2752.sizes} {c : DCell} {l : Loc} {y : Lab}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : deepAt (GD.Δ ω) q = some c)
    (missing : miss (GD.Δ ω) es c = some (l, y)) :
    opportunityKind B GD ω i = some (deepInputKind l) := by
  obtain ⟨k, rel, run⟩ := ask
  have no_form := not_form_of_deep_miss (GD.Δ ω) decoded missing
  have byte : q.2.toNat % 256 = 231 := (deepAt_some (GD.Δ ω) decoded).2.2 ▸ deep_low c
  obtain ⟨ordinary, plain⟩ := eligible_of_byte byte
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask q k, es), rel) := congrArg some run
  unfold opportunityKind
  rw [dif_pos hi, snap] <;> simp [ordinary, plain, fresh, no_form, decoded, missing]

theorem opportunity_of_deep (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (hit : DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i) :
    ∃ l, opportunityKind B GD ω i = some (deepInputKind l) := by
  obtain ⟨q, k, es, rel, c, l, run, fresh, decoded, missing⟩ := hit
  exact ⟨l, opportunity_of_deep_request B GD ω hi ⟨k, rel, run⟩ fresh decoded missing⟩

private theorem same_ask (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    {q q' : Query} {es es' : History images2752.sizes}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (ask' : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q' es') :
    q' = q ∧ es' = es := by
  obtain ⟨_, _, run⟩ := ask
  obtain ⟨_, _, run'⟩ := ask'
  have same := run'.symm.trans run
  refine ⟨?_, congrArg (fun r : RunState images2752.sizes (Empty × Coord) => r.1.2) same⟩
  let query (r : RunState images2752.sizes (Empty × Coord)) : Option Query := match r.1.1 with
    | Raw.ask p _ => some p
    | _ => none
  exact Option.some.inj (congrArg query same)

/-- A unary request retains its charge at the selected hidden source. Its hit depends on the label. -/
theorem unary_opportunity_and_hit (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (separate : ∀ q, (GD.Q ω).decode q = none ∨ (GD.M ω).decode q = none)
    {q es r j}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : (GD.M ω).decode q = some r)
    (kind : (GD.M ω).kind r = .unary) (sel : (GD.M ω).selU r = some j) (hidden : GD.hid ω es j) :
    hiddenRequest (GD.M ω) (GD.hid ω) es r = some (j, r.x) ∧
      opportunityKind B GD ω i = some .middle ∧
      (HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.M ω) (GD.hid ω) i ↔
        r.x = (GD.M ω).val j) := by
  have request : hiddenRequest (GD.M ω) (GD.hid ω) es r = some (j, r.x) := by
    simp [hiddenRequest, Uniform2754.Compiler.Tape.ReaderService.Account.selected, kind, sel, hidden,
      Option.filter]
  refine ⟨request, opportunity_of_middle_request B GD ω hi separate ask fresh decoded request, ?_⟩
  have test : (GD.M ω).Hit (GD.hid ω) es r ↔ r.x = (GD.M ω).val j := by
    simp [MData.Hit, kind, sel, hidden]
  constructor
  · rintro ⟨q', k', es', rel', r', run', _, decoded', hit⟩
    obtain ⟨sameQ, sameEs⟩ := same_ask B GD ω ask ⟨k', rel', run'⟩
    subst q'
    subst es'
    have ring : r' = r := Option.some.inj (decoded'.symm.trans decoded)
    subst r'
    exact test.mp hit
  · intro eq
    obtain ⟨k, rel, run⟩ := ask
    exact ⟨q, k, es, rel, r, run, fresh, decoded, test.mpr eq⟩

/-- Replay carries the selected unary request and its charge to the changed draw. -/
theorem unary_opportunity_after_replay (ω ω' : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (separate : ∀ q, (GD.Q ω').decode q = none ∨ (GD.M ω').decode q = none)
    {q es r j}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : (GD.M ω).decode q = some r)
    (replay : Run (gridServiceP GD.Δ B.suffix ω') (B.tree ω') (B.labels ω') i =
      Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i)
    (kind : (GD.M ω').kind r = .unary) (sel : (GD.M ω').selU r = some j) (hidden : GD.hid ω' es j) :
    hiddenRequest (GD.M ω') (GD.hid ω') es r = some (j, r.x) ∧
      opportunityKind B GD ω' i = some .middle ∧
      (HitMid (GD.Δ ω') (B.labels ω') (B.tree ω') (B.suffix ω') (GD.M ω') (GD.hid ω') i ↔
        r.x = (GD.M ω').val j) := by
  obtain ⟨k, rel, run⟩ := ask
  have moved : (GD.M ω').decode q = some r := by
    rw [(GD.M ω).dec_enc q r decoded]
    exact (GD.M ω').decode_ring r (.inl kind)
  exact unary_opportunity_and_hit B GD ω' hi separate ⟨k, rel, replay.trans run⟩ fresh moved kind sel hidden

/-- The first missing input and the guessed label determine the deep hit on a fixed request. -/
theorem deep_event_iff_of_request (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    {q : Query} {es : History images2752.sizes} {c : DCell} {l : Loc} {y : Lab}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : deepAt (GD.Δ ω) q = some c)
    (missing : miss (GD.Δ ω) es c = some (l, y)) :
    DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i ↔ (GD.Δ ω).U l = y := by
  obtain ⟨k, rel, run⟩ := ask
  constructor
  · rintro ⟨q', k', es', rel', c', l', run', _, decoded', missing'⟩
    obtain ⟨query, history⟩ := same_ask B GD ω ⟨k, rel, run⟩ ⟨k', rel', run'⟩
    subst q'
    subst es'
    have cell : c' = c := Option.some.inj (decoded'.symm.trans decoded)
    subst c'
    have pair := Option.some.inj (missing'.symm.trans missing)
    have loc : l' = l := congrArg Prod.fst pair
    simpa only [loc] using congrArg Prod.snd pair
  · intro hit
    refine ⟨q, k, es, rel, c, l, run, fresh, decoded, ?_⟩
    rw [hit]
    exact missing

private theorem dq_hit_iff_of_deep_request (ω : {ω : Ω // B.usable ω}) {i : ℕ}
    {q : Query} {es : History images2752.sizes} {c : DCell}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (decoded : deepAt (GD.Δ ω) q = some c) :
    HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.Q ω) (GD.zavail ω) i ↔
      DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i := by
  constructor
  · rintro (deep | ⟨q', k', es', rel', r, run', _, quarter, _⟩)
    · exact deep
    · obtain ⟨same, _⟩ := same_ask B GD ω ask ⟨k', rel', run'⟩
      subst q'
      have shape : Shape q := by rw [(GD.Q ω).dec_enc q r quarter]; exact ring_shape r
      rw [(shape_disj (GD.Δ ω) shape).1] at decoded
      contradiction
  · exact Or.inl

/-- A bound on the retained input label suffices even when the full word is conditioned. -/
theorem deep_count_of_label (s : Finset {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q : Query} {es : History images2752.sizes} {c : DCell} {l : Loc} {y : Lab}
    (fresh : cached q es = none)
    (context : ∀ ω ∈ s,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      deepAt (GD.Δ ω) q = some c ∧ miss (GD.Δ ω) es c = some (l, y))
    (atom : ((s.filter (fun ω => (GD.Δ ω).U l = y)).card : ℚ) ≤ s.card * (deepInputKind l).charge) :
    (∀ ω ∈ s, opportunityKind B GD ω i = some (deepInputKind l)) ∧
    ((s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i)).card : ℚ) ≤ s.card * (deepInputKind l).charge := by
  constructor
  · intro ω hω
    obtain ⟨ask, decoded, missing⟩ := context ω hω
    exact opportunity_of_deep_request B GD ω hi ask fresh decoded missing
  · have filters : s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
        (GD.Q ω) (GD.zavail ω) i) = s.filter (fun ω => (GD.Δ ω).U l = y) := by
      apply Finset.filter_congr
      intro ω hω
      obtain ⟨ask, decoded, missing⟩ := context ω hω
      exact (dq_hit_iff_of_deep_request B GD ω ask decoded).trans
        (deep_event_iff_of_request B GD ω ask fresh decoded missing)
    rw [filters]
    exact atom

theorem deep_count_of_request (s : Finset {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q : Query} {es : History images2752.sizes} {c : DCell} {l : Loc} {y : Lab}
    (fresh : cached q es = none)
    (context : ∀ ω ∈ s,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      deepAt (GD.Δ ω) q = some c ∧ miss (GD.Δ ω) es c = some (l, y))
    (word : {ω : Ω // B.usable ω} → Uniform2754.Menu.Answer) (law : UniformOn s word)
    (operand : ∀ ω ∈ s, deepOperand l (word ω) = (GD.Δ ω).U l) :
    (∀ ω ∈ s, opportunityKind B GD ω i = some (deepInputKind l)) ∧
    ((s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i)).card : ℚ) ≤ s.card * (deepInputKind l).charge := by
  apply deep_count_of_label B GD s hi fresh context
  by_cases empty : s = ∅
  · simp [empty]
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  rw [deepInputKind_charge (GD.Δ w) (context w hw).2.2]
  refine input_count s _ _ (deep_law (GD.Δ w) s _ (context w hw).2.2 word law ?_)
  intro ω hω eq
  exact (operand ω hω).trans eq

theorem opportunity_of_quarter_request (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q es r l y}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : (GD.Q ω).decode q = some r)
    (request : (GD.Q ω).request (GD.zavail ω) es r = some (l, y)) :
    opportunityKind B GD ω i = some .deep := by
  obtain ⟨k, rel, run⟩ := ask
  have enc := (GD.Q ω).dec_enc q r decoded
  have shape : Shape q := by rw [enc]; exact ring_shape r
  obtain ⟨no_deep, no_form⟩ := shape_disj (GD.Δ ω) shape
  have byte : q.2.toNat % 256 = 231 := by
    rw [enc]
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low]
  obtain ⟨ordinary, plain⟩ := eligible_of_byte byte
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask q k, es), rel) := congrArg some run
  unfold opportunityKind
  rw [dif_pos hi, snap] <;> simp [ordinary, plain, fresh, no_form, no_deep, decoded, request]

theorem opportunity_of_quarter (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q k es rel r}
    (run : Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = ((Raw.ask q k, es), rel))
    (fresh : cached q es = none) (decoded : (GD.Q ω).decode q = some r)
    (hit : (GD.Q ω).Hit (GD.zavail ω) es r) : opportunityKind B GD ω i = some .deep := by
  obtain ⟨l, request⟩ := ((GD.Q ω).hit_iff_request (GD.zavail ω) es r).mp hit
  exact opportunity_of_quarter_request B GD ω hi ⟨k, rel, run⟩ fresh decoded request

/-- On a quarter request `HitDQ` tests only the operand of the first unavailable side. -/
theorem dq_hit_iff_of_quarter_request (ω : {ω : Ω // B.usable ω}) {i : ℕ} {q es r l y}
    (ask : Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es)
    (fresh : cached q es = none) (decoded : (GD.Q ω).decode q = some r)
    (request : (GD.Q ω).request (GD.zavail ω) es r = some (l, y)) :
    HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.Q ω) (GD.zavail ω) i ↔
      (GD.Q ω).Z l = y := by
  have shape : Shape q := by rw [(GD.Q ω).dec_enc q r decoded]; exact ring_shape r
  have no_deep := (shape_disj (GD.Δ ω) shape).1
  constructor
  · rintro (⟨q', k', es', rel', c', l', run', _, deep', _⟩ |
      ⟨q', k', es', rel', r', run', _, decoded', hit⟩)
    · obtain ⟨same, _⟩ := same_ask B GD ω ask ⟨k', rel', run'⟩
      rw [same, no_deep] at deep'
      contradiction
    · obtain ⟨sameQ, sameEs⟩ := same_ask B GD ω ask ⟨k', rel', run'⟩
      subst q'
      subst es'
      have ring : r' = r := Option.some.inj (decoded'.symm.trans decoded)
      subst r'
      obtain ⟨l', hitRequest⟩ := ((GD.Q ω).hit_iff_request (GD.zavail ω) es r).mp hit
      have pair := Option.some.inj (hitRequest.symm.trans request)
      have loc : l' = l := congrArg Prod.fst pair
      simpa only [loc] using congrArg Prod.snd pair
  · intro eq
    obtain ⟨k, rel, run⟩ := ask
    refine .inr ⟨q, k, es, rel, r, run, fresh, decoded, ?_⟩
    apply ((GD.Q ω).hit_iff_request (GD.zavail ω) es r).mpr
    exact ⟨l, by rw [eq]; exact request⟩

/-- Count `HitDQ` from the retained quarter label on a group sharing the first missing input. -/
theorem quarter_count_of_label (s : Finset {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q es r l y} (fresh : cached q es = none)
    (context : ∀ ω ∈ s,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      (GD.Q ω).decode q = some r ∧ (GD.Q ω).request (GD.zavail ω) es r = some (l, y))
    (atom : ((s.filter (fun ω => (GD.Q ω).Z l = y)).card : ℚ) ≤ s.card * LiveKind.charge .deep) :
    (∀ ω ∈ s, opportunityKind B GD ω i = some .deep) ∧
    ((s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i)).card : ℚ) ≤ s.card * LiveKind.charge .deep := by
  constructor
  · intro ω hω
    obtain ⟨ask, decoded, request⟩ := context ω hω
    exact opportunity_of_quarter_request B GD ω hi ask fresh decoded request
  · have filters : s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
        (GD.Q ω) (GD.zavail ω) i) = s.filter (fun ω => (GD.Q ω).Z l = y) := by
      apply Finset.filter_congr
      intro ω hω
      obtain ⟨ask, decoded, request⟩ := context ω hω
      exact dq_hit_iff_of_quarter_request B GD ω ask fresh decoded request
    rw [filters]
    exact atom

theorem quarter_count_of_request (s : Finset {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    {q es r l y} (fresh : cached q es = none)
    (context : ∀ ω ∈ s,
      Ask (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i q es ∧
      (GD.Q ω).decode q = some r ∧ (GD.Q ω).request (GD.zavail ω) es r = some (l, y))
    (word : {ω : Ω // B.usable ω} → Uniform2754.Menu.Answer) (law : UniformOn s word)
    (operand : ∀ ω ∈ s,
      Uniform2754.Menu.Transport.encode (Uniform2754.Menu.label (word ω)) = (GD.Q ω).Z l) :
    (∀ ω ∈ s, opportunityKind B GD ω i = some .deep) ∧
    ((s.filter (fun ω => HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i)).card : ℚ) ≤ s.card * LiveKind.charge .deep := by
  apply quarter_count_of_label B GD s hi fresh context
  refine input_count s _ _ (InputLaw.word (.ordinary y.val) word law ?_)
  intro ω hω eq
  exact congrArg Fin.val ((operand ω hω).trans eq)

theorem opportunity_of_upper (ω : {ω : Ω // B.usable ω}) {i : ℕ} (hi : i < Q - 6)
    (upper_byte : ∀ q ∈ (GD.U ω).cells, q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4)
    (hit : HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i) :
    ∃ q, opportunityKind B GD ω i = some (upperInputKind q) := by
  obtain ⟨q, k, es, rel, run, fresh, mem, upper⟩ := hit
  have byte := upper_byte q mem
  have ordinary : q ≠ starQuery := by
    intro eq
    rw [eq, padQ_low] at byte
    omega
  have plain : frame q = none := by
    apply Alias29.Shortage.Replay.plain
    rw [qLow_eq, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 65536)]
    omega
  obtain ⟨no_deep, no_form⟩ := shape_disj (GD.Δ ω) (GD.us ω q mem)
  have no_ring : q.2.toNat % 256 ≠ 231 := by omega
  have no_quarter := qdecode_none (GD.Q ω) no_ring
  have no_middle := mdecode_none (GD.M ω) no_ring
  have request := ((GD.U ω).hit_iff_request es q).mp upper
  have snap : states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hi⟩ =
      some ((Raw.ask q k, es), rel) := congrArg some run
  refine ⟨q, ?_⟩
  unfold opportunityKind
  rw [dif_pos hi, snap] <;>
    simp [ordinary, plain, fresh, no_form, no_deep, no_quarter, no_middle, mem, request]

theorem installed_quarter_middle_separate {J Z : Type} [Fintype Z] [DecidableEq J]
    {F : J → Failures} {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (ω : {w : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable w})
    (q : Query) :
    let GD := WalkGates.installedGridData rows Q sites back
    (GD.Q ω).decode q = none ∨ (GD.M ω).decode q = none := by
  let t := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) t
  let h := _root_.Alias29.Contest.extend D ∅ (MemberTab.tab t)
  change (r.menu.Q r.seed h).decode q = none ∨ (r.menu.M h).decode q = none
  exact Physical.separate r.menu.active (r.menu.Q r.seed h) r.menu.visits.dummy
    (r.menu.visits.raw r.menu.active) q

theorem installed_upper_byte {J Z : Type} [Fintype Z] [DecidableEq J]
    {F : J → Failures} {T : Tags J Z} {a : Adversary size} {R : Type} {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q - 6) → Half → Half → Tables D)
    (ω : {w : SignedRow.carrier rows Q sites // (SignedRow.installedDraw rows Q sites back).usable w}) :
    let GD := WalkGates.installedGridData rows Q sites back
    ∀ q ∈ (GD.U ω).cells, q.2.toNat % 256 = 0 ∨ q.2.toNat % 256 = 4 := by
  intro q mem
  let t := SignedRow.indexAt rows Q sites back ω
  let r := SignedRow.prepare (SignedRow.compiled rows Q) t
  let h := _root_.Alias29.Contest.extend D ∅ (MemberTab.tab t)
  change q ∈ (Physical.upperData (Physical.actualUpper r.menu.keep) (r.menu.rawUpper h)).cells at mem
  exact Physical.upper_low _ _ q mem

def installedD0 (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then
    ind (∃ i < Q - 6, HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
      (B.suffix ⟨ω, hu⟩) (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i)
  else 0

def installedM (ω : Ω) (a' s' : Half) : ℚ := drawMids B ω a' s'

def installedA (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then
    ind (∃ i < Q - 6, HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
      (B.suffix ⟨ω, hu⟩) (GD.U ⟨ω, hu⟩) i)
  else 0

def installedStar (ω : Ω) (a' s' : Half) : ℚ := drawStars B ω a' s'

def installedH0 (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveH0 (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedZ (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveZ (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedHu (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then liveHu (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedJx (ω : Ω) : ℚ :=
  if hu : B.usable ω then liveJ (r6Kind B GD ⟨ω, hu⟩) (Q - 6) else 0

def installedFee (ω : Ω) (_a' _s' : Half) : ℚ :=
  if hu : B.usable ω then rowFee (r6Row B GD ⟨ω, hu⟩) (Q - 6) else 0

/-- Unconditional `hJ` from the concrete R6 classifier (audit D6, 0 open premises). -/
theorem installed_hJ (ω : {ω : Ω // B.usable ω}) :
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      installedJx B GD ω.1 := by
  unfold installedJx liveJ kindCount J
  rw [dif_pos ω.2]
  have hcard :
      ((univ.filter (fun i : Fin (Q - 6) =>
        First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) i))).card : ℚ) =
      ∑ i : Fin (Q - 6),
        ind (First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) i)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ind
    split_ifs <;> simp
  rw [hcard, Fin.sum_univ_eq_sum_range]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < Q - 6 := Finset.mem_range.mp hi
  congr 1
  apply propext
  unfold r6Kind
  rw [dif_pos hlt]
  by_cases hf : First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6) ⟨i, hlt⟩)
  · simp [hf]
  · simp only [hf, if_false]
    split_ifs <;> simp [hf]

/-- Unconditional `drawStars ≤ liveStar` via `not_first_of_star` (audit D6, 0 open premises). -/
theorem r6_star_le (hΔ : GD.Δ = B.layer) (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    drawStars B ω.1 a' s' ≤ liveStar (r6Kind B GD ω) (Q - 6) := by
  unfold drawStars starCount liveStar kindCount
  rw [dif_pos ω.2, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i hi => ?_
  have hlt : i < Q - 6 := Finset.mem_range.mp hi
  by_cases hs : Star (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i
  · have hs' : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i := by
      rw [hΔ]; exact hs
    have hnf := not_first_of_star B GD ω hlt hs'
    have hk : r6Kind B GD ω i = some .suffix := by
      unfold r6Kind
      rw [dif_pos hlt, if_neg hnf, if_pos hs']
    unfold ind
    rw [if_pos ⟨True.intro, hs⟩, if_pos hk]
  · unfold ind
    rw [if_neg (fun h => hs h.2)]
    split_ifs <;> norm_num

theorem opportunity_hJ (ω : {ω : Ω // B.usable ω}) :
    (J (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (Q - 6)) : ℚ) ≤
      liveJ (opportunityKind B GD ω) (Q - 6) := by
  have seed := installed_hJ B GD ω
  unfold installedJx at seed
  rw [dif_pos ω.2] at seed
  refine seed.trans ?_
  unfold liveJ kindCount
  refine sum_le_sum fun i mem => ind_le_one_of _ _ ?_
  intro at_seed
  have hi := mem_range.mp mem
  unfold r6Kind at at_seed
  rw [dif_pos hi] at at_seed
  dsimp only at at_seed
  apply opportunity_of_first B GD ω hi
  split_ifs at at_seed <;> first | assumption | contradiction

theorem opportunity_star_le (hΔ : GD.Δ = B.layer) (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    drawStars B ω.1 a' s' ≤ liveStar (opportunityKind B GD ω) (Q - 6) := by
  refine (r6_star_le B GD hΔ ω a' s').trans ?_
  unfold liveStar kindCount
  refine sum_le_sum fun i mem => ind_le_one_of _ _ ?_
  intro at_star
  have hi := mem_range.mp mem
  unfold r6Kind at at_star
  rw [dif_pos hi] at at_star
  dsimp only at at_star
  apply opportunity_of_star B GD ω hi
  split_ifs at at_star <;> first | assumption | contradiction

/-- Extend the opportunity schedule by zero on the unusable rows. -/
def opportunityAt (ω : Ω) (i : ℕ) : Option LiveKind :=
  if hu : B.usable ω then opportunityKind B GD ⟨ω, hu⟩ i else none

theorem opportunity_budget_on_grid (hΔ : GD.Δ = B.layer) (ω : Ω) (a' s' : Half)
    (fee : ℚ) (nonneg : 0 ≤ fee)
    (paid : ∀ hu : B.usable ω, rowFee (opportunityRow B GD ⟨ω, hu⟩) (Q - 6) ≤ fee) :
    let kind := opportunityAt B GD ω
    floorQ * liveJ kind (Q - 6) + liveH0 kind (Q - 6) +
      readerGamma' * liveZ kind (Q - 6) + liveHu kind (Q - 6) +
      floorQ * drawStars B ω a' s' ≤ fee := by
  dsimp only
  by_cases hu : B.usable ω
  · have kinds : opportunityAt B GD ω = opportunityKind B GD ⟨ω, hu⟩ := by
      funext i
      simp only [opportunityAt, dif_pos hu]
    rw [kinds]
    have hfloor : 0 ≤ floorQ := by unfold floorQ; positivity
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (opportunity_star_le B GD hΔ ⟨ω, hu⟩ a' s') hfloor) _)
    exact (opportunity_budget B GD ⟨ω, hu⟩).trans (paid hu)
  · simpa [opportunityAt, hu, liveJ, liveH0, liveZ, liveHu, kindCount, drawStars, ind]
      using nonneg

theorem installed_hD0 (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.Q ω) (GD.zavail ω) i) ≤ installedD0 B GD ω.1 a' s' := by
  unfold installedD0
  rw [dif_pos ω.2]

theorem installed_hM (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.M ω) (GD.hid ω) i) ≤ installedM B ω.1 a' s' := by
  unfold installedM drawMids
  rw [dif_pos ω.2]
  have hM : (B.gate ω a' s').M = GD.M ω := by rw [← hgate]; rfl
  have hH : (B.gate ω a' s').hid = GD.hid ω := by rw [← hgate]; rfl
  rw [hM, hH, ← hΔ]
  exact ind_hitMid_le_middleCount (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
    (GD.M ω) (GD.hid ω)

theorem installedM_le_opportunityZ (hΔ : GD.Δ = B.layer) (hgate : GD.gate Tf = B.gate)
    (ω : {ω : Ω // B.usable ω}) (a' s' : Half)
    (separate : ∀ q, (GD.Q ω).decode q = none ∨ (GD.M ω).decode q = none) :
    installedM B ω.1 a' s' ≤ liveZ (opportunityKind B GD ω) (Q - 6) := by
  unfold installedM drawMids middleCount liveZ kindCount
  rw [dif_pos ω.2, Fin.sum_univ_eq_sum_range]
  have hM : (B.gate ω a' s').M = GD.M ω := by rw [← hgate]; rfl
  have hide : (B.gate ω a' s').hid = GD.hid ω := by rw [← hgate]; rfl
  rw [hM, hide, ← hΔ]
  refine sum_le_sum fun i mem => ind_le_one_of _ _ ?_
  rintro ⟨_, middle⟩
  apply opportunity_of_middle B GD ω (mem_range.mp mem) separate
  exact (hitMid_iff_mid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
    (GD.M ω) (GD.hid ω) i).mpr middle

theorem installed_hA (ω : {ω : Ω // B.usable ω}) (a' s' : Half) :
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (GD.U ω) i) ≤ installedA B GD ω.1 a' s' := by
  unfold installedA
  rw [dif_pos ω.2]

theorem installed_d0 (ω : Ω) (a' s' : Half) : 0 ≤ installedD0 B GD ω a' s' := by
  unfold installedD0; split_ifs; exact ind_nonneg _; exact le_rfl

theorem installed_m0 (ω : Ω) (a' s' : Half) : 0 ≤ installedM B ω a' s' := by
  unfold installedM drawMids; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

theorem installed_a0 (ω : Ω) (a' s' : Half) : 0 ≤ installedA B GD ω a' s' := by
  unfold installedA; split_ifs; exact ind_nonneg _; exact le_rfl

theorem installed_z0 (ω : Ω) (a' s' : Half) : 0 ≤ installedZ B GD ω a' s' := by
  unfold installedZ; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

theorem installed_j0 (ω : Ω) : 0 ≤ installedJx B GD ω := by
  unfold installedJx; split_ifs; exact Finset.sum_nonneg fun _ _ => ind_nonneg _; exact le_rfl

/-- Unconditional pointwise budget via `ReaderLiveFees2752.budget_of_kinds` and `r6_star_le`
(`R.13.5.2`, audit D6, 0 open premises). -/
theorem installed_budget (hΔ : GD.Δ = B.layer) (ω : Ω) (a' s' : Half) :
    floorQ * installedJx B GD ω + installedH0 B GD ω a' s' +
      readerGamma' * installedZ B GD ω a' s' + installedHu B GD ω a' s' +
      floorQ * installedStar B ω a' s' ≤ installedFee B GD ω a' s' := by
  by_cases hu : B.usable ω
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee
    rw [dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu]
    have hfl : (0 : ℚ) ≤ floorQ := by unfold floorQ; norm_num
    have hst : floorQ * drawStars B ω a' s' ≤ floorQ * liveStar (r6Kind B GD ⟨ω, hu⟩) (Q - 6) :=
      mul_le_mul_of_nonneg_left (r6_star_le B GD hΔ ⟨ω, hu⟩ a' s') hfl
    have hbk := budget_of_kinds (r6Kind B GD ⟨ω, hu⟩) (r6Row B GD ⟨ω, hu⟩) (Q - 6)
      (r6_kind_row B GD ⟨ω, hu⟩)
    linarith
  · unfold installedJx installedH0 installedZ installedHu installedStar installedFee drawStars
    rw [dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu]
    norm_num

def dqStepFee (kind : Option LiveKind) : ℚ :=
  Uniform2754.Menu.m * ind (kind = some .deep) + rateV * ind (kind = some .guard) +
    floorQ * ind (kind = some .low)

def dqStepHit (i : ℕ) (ω : Ω) : Prop := ∃ hu : B.usable ω,
  HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
    (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i

/-- Sum the per-step deep and quarter comparisons against one opportunity fee at each step. -/
theorem eD_of_opportunity_step_bounds
    (step : ∀ i < Q - 6,
      (∑ ω : Ω, ind (dqStepHit B GD i ω)) ≤ ∑ ω : Ω, dqStepFee (opportunityAt B GD ω i)) :
    (∑ ω : Ω, installedD0 B GD ω 0 0) ≤ ∑ ω : Ω, liveH0 (opportunityAt B GD ω) (Q - 6) := by
  calc
    (∑ ω : Ω, installedD0 B GD ω 0 0) ≤ ∑ ω : Ω, ∑ i ∈ range (Q - 6), ind (dqStepHit B GD i ω) := by
      refine sum_le_sum fun ω _ => ?_
      by_cases hu : B.usable ω
      · rw [installedD0, dif_pos hu]
        by_cases event : ∃ i < Q - 6,
            HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
              (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i
        · obtain ⟨i, hi, win⟩ := event
          exact (ind_le_one_of _ (dqStepHit B GD i ω) (fun _ => ⟨hu, win⟩)).trans
            (single_le_sum (fun j _ => ind_nonneg (dqStepHit B GD j ω)) (mem_range.mpr hi))
        · rw [ind, if_neg event]
          exact sum_nonneg fun j _ => ind_nonneg (dqStepHit B GD j ω)
      · rw [installedD0, dif_neg hu]
        exact sum_nonneg fun j _ => ind_nonneg (dqStepHit B GD j ω)
    _ = ∑ i ∈ range (Q - 6), ∑ ω : Ω, ind (dqStepHit B GD i ω) := sum_comm
    _ ≤ ∑ i ∈ range (Q - 6), ∑ ω : Ω, dqStepFee (opportunityAt B GD ω i) :=
      sum_le_sum fun i hi => step i (mem_range.mp hi)
    _ = ∑ ω : Ω, liveH0 (opportunityAt B GD ω) (Q - 6) := by
      rw [sum_comm]
      simp only [dqStepFee, liveH0, kindCount, sum_add_distrib, mul_sum]

/-- A group at one suffix step pays only its own deep or quarter charge. -/
theorem eD_of_opportunity_groups {C : ℕ → Type} [∀ i, Fintype (C i)]
    (group : ∀ i, Ω → C i) (price : ∀ i, C i → ℚ)
    (funds : ∀ i < Q - 6, ∀ ω, price i (group i ω) ≤ dqStepFee (opportunityAt B GD ω i))
    (count : ∀ i < Q - 6, ∀ c : C i,
      let s := univ.filter (fun ω => group i ω = c)
      ((s.filter (dqStepHit B GD i)).card : ℚ) ≤ s.card * price i c) :
    (∑ ω : Ω, installedD0 B GD ω 0 0) ≤ ∑ ω : Ω, liveH0 (opportunityAt B GD ω) (Q - 6) := by
  apply eD_of_opportunity_step_bounds B GD
  intro i hi
  rw [← sum_fiberwise (s := univ) (g := group i),
    ← sum_fiberwise (s := univ) (g := group i) (f := fun ω => dqStepFee (opportunityAt B GD ω i))]
  refine sum_le_sum fun c _ => ?_
  have paid := sum_le_sum (s := univ.filter (fun ω => group i ω = c))
    (f := fun _ => price i c) (g := fun ω => dqStepFee (opportunityAt B GD ω i)) (fun ω mem => by
      rw [← (mem_filter.mp mem).2]
      exact funds i hi ω)
  rw [show (∑ ω ∈ univ.filter (fun ω => group i ω = c), ind (dqStepHit B GD i ω)) =
    (((univ.filter (fun ω => group i ω = c)).filter (dqStepHit B GD i)).card : ℚ) by
      rw [← sum_boole] <;> rfl]
  exact (count i hi c).trans (by simpa only [sum_const, nsmul_eq_mul] using paid)

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eD` by applying `ReaderLiveFees2752.fibre_hits`
per location `l` and `ReaderLiveFees2752.eD_of` / `union_hits3`. -/
theorem eD_of_fibre_hits {L : Type} [Fintype L]
    (C V_fib : L → Type) [∀ l, Fintype (C l)] [∀ l, Fintype (V_fib l)]
    (e : ∀ l, (Ω × Half × Half) ≃ C l × V_fib l)
    (test hit : L → Ω → Half → Half → Prop) (rate : L → ℚ)
    (hr0 : ∀ l, 0 ≤ rate l)
    (hH : ∀ ω a' s', installedH0 B GD ω a' s' = ∑ l, rate l * ind (test l ω a' s'))
    (cover : ∀ ω a' s',
      (∃ hu : B.usable ω, ∃ i < Q - 6, HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.suffix ⟨ω, hu⟩) (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i) →
      ∃ l, test l ω a' s' ∧ hit l ω a' s')
    (indep : ∀ l c v v',
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      test l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1 ((e l).symm (c, v')).2.2)
    (count : ∀ l c v,
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      (∑ v', ind (hit l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1
        ((e l).symm (c, v')).2.2)) ≤ rate l * Fintype.card (V_fib l)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedD0 B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedH0 B GD ω a' s' := by
  refine eD_of (installedD0 B GD) (installedH0 B GD)
    (fun ω _ _ => ∃ hu : B.usable ω, ∃ i < Q - 6,
      HitDQ (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
        (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i)
    test hit rate ?_ hH cover ?_
  · intro ω a' s'
    unfold installedD0
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      exact ind_le_one_of _ _ (fun h => ⟨hu, h⟩)
    · rw [dif_neg hu]
      exact ind_nonneg _
  · intro l
    rw [sum3_eq (fun ω a' s' => ind (test l ω a' s' ∧ hit l ω a' s')),
        sum3_eq (fun ω a' s' => rate l * ind (test l ω a' s'))]
    exact fibre_hits (e l) (fun x => test l x.1 x.2.1 x.2.2)
      (fun x => hit l x.1 x.2.1 x.2.2) (rate l) (hr0 l) (indep l) (count l)

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eM` by applying `ReaderLiveFees2752.fibre_hits`
per step `i : Fin (Q - 6)` with rate `readerGamma`. -/
theorem eM_of_fibre_hits
    (C V_fib : Fin (Q - 6) → Type) [∀ i, Fintype (C i)] [∀ i, Fintype (V_fib i)]
    (e : ∀ i, (Ω × Half × Half) ≃ C i × V_fib i)
    (test hit : Fin (Q - 6) → Ω → Half → Half → Prop)
    (hr0 : 0 ≤ readerGamma)
    (hZ : ∀ ω a' s', installedZ B GD ω a' s' = ∑ i : Fin (Q - 6), ind (test i ω a' s'))
    (hM_step : ∀ ω a' s' (i : Fin (Q - 6)),
      (∃ hu : B.usable ω, Mid (gridServiceP B.layer B.suffix ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.labels ⟨ω, hu⟩) (B.gate ⟨ω, hu⟩ a' s').M (B.gate ⟨ω, hu⟩ a' s').hid i.val) →
      test i ω a' s' ∧ hit i ω a' s')
    (indep : ∀ i c v v',
      test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
      test i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1 ((e i).symm (c, v')).2.2)
    (count : ∀ i c v,
      test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
      (∑ v', ind (hit i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1
        ((e i).symm (c, v')).2.2)) ≤ readerGamma * Fintype.card (V_fib i)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedM B ω a' s') ≤
      readerGamma * ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedZ B GD ω a' s' := by
  have hstep : ∀ ω a' s', installedM B ω a' s' ≤
      ∑ i : Fin (Q - 6), ind (test i ω a' s' ∧ hit i ω a' s') := by
    intro ω a' s'
    unfold installedM drawMids middleCount
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      refine Finset.sum_le_sum fun i _ => ind_le_one_of _ _ (fun h => hM_step ω a' s' i ⟨hu, h.2⟩)
    · rw [dif_neg hu]
      exact Finset.sum_nonneg fun _ _ => ind_nonneg _
  calc (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedM B ω a' s')
      ≤ ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, ∑ i : Fin (Q - 6), ind (test i ω a' s' ∧ hit i ω a' s') :=
        Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun s' _ =>
          hstep ω a' s'
    _ = ∑ x : Ω × Half × Half, ∑ i : Fin (Q - 6), ind (test i x.1 x.2.1 x.2.2 ∧ hit i x.1 x.2.1 x.2.2) :=
        sum3_eq _
    _ = ∑ i : Fin (Q - 6), ∑ x : Ω × Half × Half, ind (test i x.1 x.2.1 x.2.2 ∧ hit i x.1 x.2.1 x.2.2) :=
        Finset.sum_comm
    _ ≤ ∑ i : Fin (Q - 6), ∑ x : Ω × Half × Half, readerGamma * ind (test i x.1 x.2.1 x.2.2) :=
        Finset.sum_le_sum fun i _ =>
          fibre_hits (e i) (fun x => test i x.1 x.2.1 x.2.2) (fun x => hit i x.1 x.2.1 x.2.2)
            readerGamma hr0 (indep i) (count i)
    _ = ∑ x : Ω × Half × Half, ∑ i : Fin (Q - 6), readerGamma * ind (test i x.1 x.2.1 x.2.2) :=
        Finset.sum_comm
    _ = readerGamma * ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedZ B GD ω a' s' := by
        rw [sum3_eq (installedZ B GD), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hZ x.1 x.2.1 x.2.2, Finset.mul_sum]

/-- Audit D5 (`R.13.5.2`, `R.13.6.2`): proves `eA` by applying `ReaderLiveFees2752.fibre_hits`
per location `l` and `ReaderLiveFees2752.eD_of` / `union_hits3`. -/
theorem eA_of_fibre_hits {L : Type} [Fintype L]
    (C V_fib : L → Type) [∀ l, Fintype (C l)] [∀ l, Fintype (V_fib l)]
    (e : ∀ l, (Ω × Half × Half) ≃ C l × V_fib l)
    (test hit : L → Ω → Half → Half → Prop) (rate : L → ℚ)
    (hr0 : ∀ l, 0 ≤ rate l)
    (hH : ∀ ω a' s', installedHu B GD ω a' s' = ∑ l, rate l * ind (test l ω a' s'))
    (cover : ∀ ω a' s',
      (∃ hu : B.usable ω, ∃ i < Q - 6, HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
        (B.suffix ⟨ω, hu⟩) (GD.U ⟨ω, hu⟩) i) →
      ∃ l, test l ω a' s' ∧ hit l ω a' s')
    (indep : ∀ l c v v',
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      test l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1 ((e l).symm (c, v')).2.2)
    (count : ∀ l c v,
      test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
      (∑ v', ind (hit l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1
        ((e l).symm (c, v')).2.2)) ≤ rate l * Fintype.card (V_fib l)) :
    (∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedA B GD ω a' s') ≤
      ∑ ω : Ω, ∑ a' : Half, ∑ s' : Half, installedHu B GD ω a' s' := by
  refine eD_of (installedA B GD) (installedHu B GD)
    (fun ω _ _ => ∃ hu : B.usable ω, ∃ i < Q - 6,
      HitUp (GD.Δ ⟨ω, hu⟩) (B.labels ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩) (B.suffix ⟨ω, hu⟩)
        (GD.U ⟨ω, hu⟩) i)
    test hit rate ?_ hH cover ?_
  · intro ω a' s'
    unfold installedA
    by_cases hu : B.usable ω
    · rw [dif_pos hu]
      exact ind_le_one_of _ _ (fun h => ⟨hu, h⟩)
    · rw [dif_neg hu]
      exact ind_nonneg _
  · intro l
    rw [sum3_eq (fun ω a' s' => ind (test l ω a' s' ∧ hit l ω a' s')),
        sum3_eq (fun ω a' s' => rate l * ind (test l ω a' s'))]
    exact fibre_hits (e l) (fun x => test l x.1 x.2.1 x.2.2)
      (fun x => hit l x.1 x.2.1 x.2.2) (rate l) (hr0 l) (indep l) (count l)

#print axioms r6_kind_row
#print axioms deepInputKind_charge
#print axioms opportunity_eligible_ask
#print axioms opportunity_budget
#print axioms opportunity_rowFee_le
#print axioms opportunity_of_first
#print axioms opportunity_of_star
#print axioms eligible_of_byte
#print axioms opportunity_of_middle_request
#print axioms opportunity_of_middle
#print axioms unary_opportunity_and_hit
#print axioms unary_opportunity_after_replay
#print axioms opportunity_of_deep_request
#print axioms opportunity_of_deep
#print axioms deep_event_iff_of_request
#print axioms dq_hit_iff_of_deep_request
#print axioms deep_count_of_label
#print axioms deep_count_of_request
#print axioms opportunity_of_quarter_request
#print axioms opportunity_of_quarter
#print axioms dq_hit_iff_of_quarter_request
#print axioms quarter_count_of_label
#print axioms quarter_count_of_request
#print axioms opportunity_of_upper
#print axioms installed_quarter_middle_separate
#print axioms installed_upper_byte
#print axioms opportunity_hJ
#print axioms opportunity_star_le
#print axioms opportunity_budget_on_grid
#print axioms not_form_starQuery
#print axioms not_first_of_star
#print axioms installed_hJ
#print axioms r6_star_le
#print axioms installed_hD0
#print axioms installed_hM
#print axioms installedM_le_opportunityZ
#print axioms installed_hA
#print axioms installed_d0
#print axioms installed_m0
#print axioms installed_a0
#print axioms installed_z0
#print axioms installed_j0
#print axioms installed_budget
#print axioms eD_of_opportunity_step_bounds
#print axioms eD_of_opportunity_groups
#print axioms eD_of_fibre_hits
#print axioms eM_of_fibre_hits
#print axioms eA_of_fibre_hits
end LiveFees
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
