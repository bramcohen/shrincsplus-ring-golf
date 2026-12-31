import Uniform2752FinalPExtMeterBaseB
import Uniform2754TransportBottomDriverLiveDigest
import Uniform2754TransportBottomDriverLists

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M3 of the comparison build plan (A38), lane IA, on the corrected base `Uniform2752FinalPExtMeterBaseB`: the saved-predecessor reserve bound.
`BoundedExt P game C n` (for every first step, `m₀`, `e₀`, `init`, `past`, and every timed tape family `V`: `pathAvgExt P pg game C L es rel m₀ e₀ init past V ≤ reserve (price game C) (n + e₀) (past ∨ seenMain game.covered C init)`),
`bounded_ext` (by induction on `n`, for all `m₀ e₀`), `fixed_pay_ext` (the case `(m₀, e₀) = (P.initMem, 0)`, i.e. `FixedLists` for `rewardExt`), `posted_pay_ext` (with `averaged`).
Adapted from `Meter.bounded`, `Meter.fixed_pay`, `Meter.posted_pay` (OuterMeterBase / Bound / Move / Posted); changes: the gauge `J` is the policy `P` (`J.x = P.x`); the fee and the marks come from `P.choose` on the
first snapshot (`final_front_ext`, `expose_ext`, with `stepState_shift` as the one new induction); a digest step (hash answered by the frame, or sign) is idle with rate `⟨1,0,0⟩`, so the saved ticks stay `e₀` and
`digest_move` is applied at index `n + e₀`; the `other` step uses `fresh_move_ext`: `ext_reserve_step` at index `n + (e₀ + 1 - k)` after a convex split of the average (`avg_convex`, from `P.incidence`), with `k ≤ e₀ + 1`
giving `n + (e₀ + 1 - k) + k = n + 1 + e₀`; `stopped_pay_ext` uses `idle_none`.
Status of the inputs: none open; the hypotheses are those of the landed meter (`quiet`, `safe`, `timed`, `eq`) plus the fields of `ExtPolicy`. Joint satisfiability: as in `Uniform2752FinalPExtMeterBaseB`.
-/
set_option autoImplicit false

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate ext_reserve_step)
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable {sz : Sizes} {K Mem : Type}

def BoundedExt (P : ExtPolicy sz K Mem) (game : Game _root_.Alias29.Digest.Answer)
    (C : List _root_.Alias29.Digest.Answer) (n : ℕ) : Prop :=
  ∀ (pg : Raw sz Bool) (L : ℕ) (es : History sz) (rel : K × Coord → Bool)
    (m₀ : Mem) (e₀ : ℕ) (init : State) (past : Prop)
    (V : Tape n → Channel sz (K × Coord)), Timed V es.length →
    pathAvgExt P pg game C L es rel m₀ e₀ init past V ≤
      reserve (price game C) (n + e₀) (past ∨ seenMain game.covered C init)

theorem stepState_succ_lt (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n)
    (S : Fin n → Snapshot sz K) (m : Mem) (e : ℕ) (i : ℕ) (h : i < n) :
    stepState P d S m e (i + 1) =
      ((P.choose (stepState P d S m e i).1 (stepState P d S m e i).2 (S ⟨i, h⟩)).next (d ⟨i, h⟩),
        (stepState P d S m e i).2 + 1 -
          (P.choose (stepState P d S m e i).1 (stepState P d S m e i).2 (S ⟨i, h⟩)).rate.k) := by
  rw [stepState, dif_pos h]

theorem stepState_succ_ge (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n)
    (S : Fin n → Snapshot sz K) (m : Mem) (e : ℕ) (i : ℕ) (h : ¬ i < n) :
    stepState P d S m e (i + 1) = stepState P d S m e i := by
  rw [stepState, dif_neg h]

theorem stepState_shift (P : ExtPolicy sz K Mem) {n : ℕ} (z : Answer) (d : Tape n)
    (S : Fin (n + 1) → Snapshot sz K) (m₀ : Mem) (e₀ : ℕ) (j : ℕ) :
    stepState P (put z d) S m₀ e₀ (j + 1) =
      stepState P d (fun i => S i.succ) ((P.choose m₀ e₀ (S 0)).next z)
        (e₀ + 1 - (P.choose m₀ e₀ (S 0)).rate.k) j := by
  induction j with
  | zero =>
    rw [stepState_succ_lt P (put z d) S m₀ e₀ 0 (Nat.succ_pos n)]
    first
    | rfl
    | simp [stepState, put]
  | succ j ih =>
    by_cases h : j < n
    · rw [stepState_succ_lt P (put z d) S m₀ e₀ (j + 1) (Nat.succ_lt_succ h), ih,
        stepState_succ_lt P d _ _ _ j h]
      first
      | rfl
      | simp [put]
    · rw [stepState_succ_ge P (put z d) S m₀ e₀ (j + 1) (fun h' => h (Nat.lt_of_succ_lt_succ h')), ih,
        stepState_succ_ge P d _ _ _ j h]

theorem traceChoices_zero (P : ExtPolicy sz K Mem) {n : ℕ} (z : Answer) (d : Tape n)
    (S : Fin (n + 1) → Snapshot sz K) (m₀ : Mem) (e₀ : ℕ) :
    traceChoices P (n + 1) (put z d) S m₀ e₀ 0 = P.choose m₀ e₀ (S 0) := by
  unfold traceChoices
  simp [stepState]

theorem traceChoices_succ (P : ExtPolicy sz K Mem) {n : ℕ} (z : Answer) (d : Tape n)
    (S : Fin (n + 1) → Snapshot sz K) (m₀ : Mem) (e₀ : ℕ) (i : Fin n) :
    traceChoices P (n + 1) (put z d) S m₀ e₀ i.succ =
      traceChoices P n d (fun j => S j.succ) ((P.choose m₀ e₀ (S 0)).next z)
        (e₀ + 1 - (P.choose m₀ e₀ (S 0)).rate.k) i := by
  unfold traceChoices
  rw [Fin.val_succ, stepState_shift]

theorem final_front_ext (P : ExtPolicy sz K Mem) {n : ℕ} (d : Tape n)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (es : History sz) (rel : K × Coord → Bool) (past : Prop) (z : Answer) (t : Raw sz Bool)
    (m₀ : Mem) (e₀ : ℕ) (y : State) (l : States sz K) :
    front t es rel (finalPayExt P (put z d) game C m₀ e₀ past) y l =
      ENNReal.ofReal ((P.choose m₀ e₀ (some ((t, es), rel))).rate.fee : ℝ) +
        finalPayExt P d game C ((P.choose m₀ e₀ (some ((t, es), rel))).next z)
          (e₀ + 1 - (P.choose m₀ e₀ (some ((t, es), rel))).rate.k)
          (past ∨ (P.choose m₀ e₀ (some ((t, es), rel))).mark z) y l := by
  have hc0 : traceChoices P (n + 1) (put z d) (fun j => (((t, es), rel) :: l)[j.val]?) m₀ e₀ 0 =
      P.choose m₀ e₀ (some ((t, es), rel)) := by
    rw [traceChoices_zero]
    simp
  have hcs (i : Fin n) :
      traceChoices P (n + 1) (put z d) (fun j => (((t, es), rel) :: l)[j.val]?) m₀ e₀ i.succ =
        traceChoices P n d (fun j => l[j.val]?) ((P.choose m₀ e₀ (some ((t, es), rel))).next z)
          (e₀ + 1 - (P.choose m₀ e₀ (some ((t, es), rel))).rate.k) i := by
    rw [traceChoices_succ]
    simp
  unfold front finalPayExt
  rw [Fin.sum_univ_succ]
  simp only [hc0, hcs, Fin.exists_fin_succ]
  simp only [put, Fin.cons_zero, Fin.cons_succ, add_assoc]
  congr 1
  congr 1
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 = @ite ℝ≥0∞ q b 1 0 := by
    have he := propext h
    subst q
    rw [Subsingleton.elim a b]
  apply aux
  first
  | (simp only [or_assoc]; done)
  | tauto

theorem expose_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer) {n : ℕ}
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State)
    (past : Prop) (U : Tape (n + 1) → Channel sz (K × Coord))
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) P.x frame pg es rel (n + 1) L init
        (finalPayExt P (put z d) game C m₀ e₀ past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) P.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPayExt P (put z d) game C m₀ e₀ past)))) :
    pathAvgExt P pg game C L es rel m₀ e₀ init past U =
      ENNReal.ofReal ((P.choose m₀ e₀ (some ((pg, es), rel))).rate.fee : ℝ) +
        avg singleDraw (fun z => expectedValue dist fun y =>
          pathAvgExt P (next z y).1.1 game C l (next z y).1.2 (next z y).2
            ((P.choose m₀ e₀ (some ((pg, es), rel))).next z)
            (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k) (future y)
            (past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) (tailChannel U z)) := by
  unfold pathAvgExt
  rw [avg_put, ← avg_const singleDraw
    (ENNReal.ofReal ((P.choose m₀ e₀ (some ((pg, es), rel))).rate.fee : ℝ)), ← avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPayExt P (put z d) game C m₀ e₀ past) =
      fun y l' => ENNReal.ofReal ((P.choose m₀ e₀ (some ((pg, es), rel))).rate.fee : ℝ) +
        finalPayExt P d game C ((P.choose m₀ e₀ (some ((pg, es), rel))).next z)
          (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)
          (past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) y l' := by
    funext y l'
    exact final_front_ext P d game C es rel past z pg m₀ e₀ y l'
  simp only [branch z, eq]
  simp only [path, EV, expectedValue_add, ev_const, avg_add, avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) P.x frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPayExt P t game C ((P.choose m₀ e₀ (some ((pg, es), rel))).next z)
      (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)
      (past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z)))

theorem avg_convex (RB U : ℝ≥0∞) (fl : Answer → Prop) (h : ℚ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (inc : avg singleDraw (fun z => ENNReal.ofReal (flag (fl z) : ℝ)) ≤ ENNReal.ofReal (h : ℝ))
    (V : Answer → ℝ≥0∞) (hV : ∀ z, V z ≤ RB + U * ENNReal.ofReal (flag (fl z) : ℝ)) :
    avg singleDraw V ≤ ENNReal.ofReal (h : ℝ) * (RB + U) + ENNReal.ofReal ((1 - h : ℚ) : ℝ) * RB := by
  have s : ENNReal.ofReal (h : ℝ) + ENNReal.ofReal ((1 - h : ℚ) : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr h0) (Rat.cast_nonneg.mpr (by linarith))]
    rw [show ((h : ℝ) + ((1 - h : ℚ) : ℝ)) = 1 by push_cast; ring]
    exact ENNReal.ofReal_one
  have e1 : ENNReal.ofReal (h : ℝ) * (RB + U) + ENNReal.ofReal ((1 - h : ℚ) : ℝ) * RB =
      RB + U * ENNReal.ofReal (h : ℝ) := by
    calc _ = (ENNReal.ofReal (h : ℝ) + ENNReal.ofReal ((1 - h : ℚ) : ℝ)) * RB +
          U * ENNReal.ofReal (h : ℝ) := by ring
      _ = _ := by rw [s, one_mul, add_comm]
  rw [e1]
  refine (avg_mono singleDraw hV).trans ?_
  rw [avg_add, avg_const]
  apply add_le_add le_rfl
  have eq : avg singleDraw (fun z => U * ENNReal.ofReal (flag (fl z) : ℝ)) =
      U * avg singleDraw (fun z => ENNReal.ofReal (flag (fl z) : ℝ)) := by
    simp only [avg, mul_sum, mul_assoc]
  rw [eq]
  exact mul_le_mul' le_rfl inc

theorem fresh_move_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer) {n : ℕ}
    (es : History sz) (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State) (past : Prop) :
    ENNReal.ofReal ((P.choose m₀ e₀ (some ((pg, es), rel))).rate.fee : ℝ) +
      avg singleDraw (fun z =>
        reserve (price game C)
          (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k))
          ((past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) ∨
            seenMain game.covered C init)) ≤
      reserve (price game C) (n + 1 + e₀) (past ∨ seenMain game.covered C init) := by
  obtain ⟨lo, hi, _⟩ := rates game C
  have small : Alt131.c ≤ price game C := le_max_left _ _
  have hv := P.valid m₀ e₀ (some ((pg, es), rel))
  have hb := P.budget m₀ e₀ (some ((pg, es), rel))
  have inc := P.incidence m₀ e₀ (some ((pg, es), rel))
  have hm : n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k) +
      (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k = n + 1 + e₀ := by omega
  have step := ext_reserve_step lo hi small _ hv
    (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)) past
    (seenMain game.covered C init)
  rw [hm] at step
  have hT : reserve (price game C)
      (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)) True =
      fullCost (price game C)
        (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)) := if_pos trivial
  have hle : reserve (price game C)
        (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k))
        (past ∨ seenMain game.covered C init) ≤
      reserve (price game C)
        (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k)) True := by
    rw [hT]
    exact reserve_le lo hi _ _
  obtain ⟨U, hU⟩ := le_iff_exists_add.mp hle
  have hV : ∀ z, reserve (price game C)
      (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k))
      ((past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) ∨ seenMain game.covered C init) ≤
      reserve (price game C)
        (n + (e₀ + 1 - (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k))
        (past ∨ seenMain game.covered C init) +
      U * ENNReal.ofReal (flag ((P.choose m₀ e₀ (some ((pg, es), rel))).mark z) : ℝ) := by
    intro z
    by_cases hz : (P.choose m₀ e₀ (some ((pg, es), rel))).mark z
    · have e1 : ((past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) ∨
          seenMain game.covered C init) = True := eq_true (Or.inl (Or.inr hz))
      rw [e1, hU]
      simp only [flag, if_pos hz, Rat.cast_one, ENNReal.ofReal_one, mul_one, le_refl]
    · have e2 : ((past ∨ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) ∨
          seenMain game.covered C init) = (past ∨ seenMain game.covered C init) :=
        propext ⟨fun h => h.elim (fun h' => h'.elim Or.inl (fun a => (hz a).elim)) Or.inr,
          fun h => h.elim (fun p => Or.inl (Or.inl p)) Or.inr⟩
      rw [e2]
      simp only [flag, if_neg hz, Rat.cast_zero, ENNReal.ofReal_zero, mul_zero, add_zero, le_refl]
  have hconv := avg_convex _ U ((P.choose m₀ e₀ (some ((pg, es), rel))).mark)
    (P.choose m₀ e₀ (some ((pg, es), rel))).rate.hit hv.2.2.1 hv.2.2.2.1 inc _ hV
  refine le_trans (add_le_add le_rfl hconv) ?_
  rw [← hU]
  exact step

theorem by_digest_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer) {n : ℕ}
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State)
    (past : Prop) (U : Tape (n + 1) → Channel sz (K × Coord))
    (ih : BoundedExt P game C n) (ok : Timed U es.length)
    (idle : (P.choose m₀ e₀ (some ((pg, es), rel))).rate = ⟨1, 0, 0⟩ ∧
      (∀ z, ¬ (P.choose m₀ e₀ (some ((pg, es), rel))).mark z) ∧
      ∀ z, (P.choose m₀ e₀ (some ((pg, es), rel))).next z = m₀)
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (more : ∀ z y, ∃ e, (next z y).1.2 = e :: es)
    (price_ok : ¬ seenMain game.covered C init →
      expectedValue dist (fun y => phi game.covered C (future y).core) ≤
        ENNReal.ofReal ((price game C : ℚ) : ℝ))
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) P.x frame pg es rel (n + 1) L init
        (finalPayExt P (put z d) game C m₀ e₀ past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) P.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPayExt P (put z d) game C m₀ e₀ past)))) :
    pathAvgExt P pg game C L es rel m₀ e₀ init past U ≤
      reserve (price game C) (n + 1 + e₀) (past ∨ seenMain game.covered C init) := by
  obtain ⟨hr, hm, hn⟩ := idle
  have hf : (P.choose m₀ e₀ (some ((pg, es), rel))).rate.fee = 0 := by rw [hr]
  have hk : (P.choose m₀ e₀ (some ((pg, es), rel))).rate.k = 1 := by rw [hr]
  have hm' : ∀ z, (P.choose m₀ e₀ (some ((pg, es), rel))).mark z = False :=
    fun z => eq_false (hm z)
  rw [expose_ext P pg game C L es rel m₀ e₀ init past U dist next future l branch]
  simp only [hf, hk, hn, hm', or_false, Rat.cast_zero, ENNReal.ofReal_zero, zero_add,
    Nat.add_sub_cancel]
  rw [show n + 1 + e₀ = n + e₀ + 1 by omega,
    ← avg_const singleDraw (reserve (price game C) (n + e₀ + 1) (past ∨ seenMain game.covered C init))]
  apply avg_mono
  intro z
  refine le_trans ?_ (digest_move (n := n + e₀) game C init past dist future price_ok)
  apply expectedValue_mono
  intro y
  apply ih
  obtain ⟨v, hv⟩ := more z y
  rw [hv]
  exact tail_timed es U ok z v

def issueNextE {n : ℕ} (x : K × Coord → Label) (es : History sz) (rel : K × Coord → Bool)
    (U : Tape (n + 1) → Channel sz (K × Coord)) (m : Message)
    (k : Option (Signature sz) → Raw sz Bool)
    (z : Answer) (p : Option (Salt × _root_.Alias29.Digest.Answer) × State) : RunState sz (K × Coord) :=
  let y := fun i => rel i || (_root_.Uniform2754.Compiler.Tape.pick U z).grant es m i
  let v := PublicRun.visible x y
  let r := (_root_.Uniform2754.Compiler.Tape.pick U z).payload es m v p.1
  ((k r, .issue m r :: es), y)

def otherNextE {n : ℕ} (x : K × Coord → Label) (es : History sz) (rel : K × Coord → Bool)
    (U : Tape (n + 1) → Channel sz (K × Coord)) (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (_ : State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible x rel
  let r := (cached q es).getD ((_root_.Uniform2754.Compiler.Tape.pick U z).other es q v)
  ((k r, .read q r :: es), rel)

def digestNextE {n : ℕ} (x : K × Coord → Label) (es : History sz) (rel : K × Coord → Bool)
    (U : Tape (n + 1) → Channel sz (K × Coord)) (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (p : Option _root_.Alias29.Digest.Answer × State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible x rel
  let r := (cached q es).getD ((_root_.Uniform2754.Compiler.Tape.pick U z).fiber es q v p.1)
  ((k r, .read q r :: es), rel)

theorem issue_bound_ext (P : ExtPolicy sz K Mem) (game : Game _root_.Alias29.Digest.Answer)
    (C : List _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ) (es : History sz)
    (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State) (past : Prop)
    (U : Tape (n + 1) → Channel sz (K × Coord))
    (ih : BoundedExt P game C n) (ok : Timed U es.length)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    pathAvgExt P (.sign m k) game C (L + 1) es rel m₀ e₀ init past U ≤
      reserve (price game C) (n + 1 + e₀) (past ∨ seenMain game.covered C init) := by
  have idle := P.idle_frame m₀ e₀ (.sign m k) es rel rfl
  refine by_digest_ext P _ game C (L + 1) es rel m₀ e₀ init past U ih ok idle
    (signStep (config game) m init) (issueNextE P.x es rel U m k) Prod.snd L
    (fun _ _ => ⟨_, rfl⟩) ?_ ?_
  · intro clear
    have h := signStep_phi_le game.covered C (config game) m init
    rw [unseen game.covered C _ clear] at h
    exact h.trans bot_le
  intro z t
  rw [path_sign]
  have h := ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0)) (by simp [put])
  simp only [h.1, h.2.1, issueNextE, _root_.Uniform2754.Compiler.Tape.pick]

theorem hash_bound_ext (P : ExtPolicy sz K Mem) (game : Game _root_.Alias29.Digest.Answer)
    (C : List _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ) (es : History sz)
    (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State) (past : Prop)
    (U : Tape (n + 1) → Channel sz (K × Coord))
    (ih : BoundedExt P game C n) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) {x m} (e : frame q = some (x, m)) :
    pathAvgExt P (.ask q k) game C L es rel m₀ e₀ init past U ≤
      reserve (price game C) (n + 1 + e₀) (past ∨ seenMain game.covered C init) := by
  have idle := P.idle_frame m₀ e₀ (.ask q k) es rel (by simp [e])
  refine by_digest_ext P _ game C L es rel m₀ e₀ init past U ih ok idle
    (hqStep (config game) x m init) (digestNextE P.x es rel U q k) Prod.snd L
    (fun _ _ => ⟨_, rfl⟩) ?_ ?_
  · intro clear
    have h := hqStep_phi_le game.covered C (config game) x m init
    rw [unseen game.covered C _ clear, zero_add] at h
    exact h.trans (rates game C).2.2
  intro z t
  rw [path_hash (e := e)]
  have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
    (by simp [put])).2.2.1
  simp only [h, digestNextE, _root_.Uniform2754.Compiler.Tape.pick]

theorem other_bound_ext (P : ExtPolicy sz K Mem) (game : Game _root_.Alias29.Digest.Answer)
    (C : List _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ) (es : History sz)
    (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State) (past : Prop)
    (U : Tape (n + 1) → Channel sz (K × Coord)) (quiet : game.oth = pure false)
    (ih : BoundedExt P game C n) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) (e : frame q = none) :
    pathAvgExt P (.ask q k) game C L es rel m₀ e₀ init past U ≤
      reserve (price game C) (n + 1 + e₀) (past ∨ seenMain game.covered C init) := by
  refine le_trans (le_of_eq (expose_ext P _ game C L es rel m₀ e₀ init past U
    (otherStep (config game) init) (otherNextE P.x es rel U q k) id L ?_)) ?_
  · intro z t
    rw [path_other (e := e)]
    have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
      (by simp [put])).2.2.2
    simp only [h, otherNextE, _root_.Uniform2754.Compiler.Tape.pick, id]
  · rw [Stopped.silent game quiet]
    refine le_trans ?_ (fresh_move_ext P (.ask q k) game C es rel m₀ e₀ init past)
    apply add_le_add le_rfl
    apply avg_mono
    intro z
    rw [expectedValue_pure]
    exact ih _ _ _ _ _ _ _ _ _ (tail_timed es U ok z _)

theorem stopped_pay_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer) {n : ℕ}
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (m₀ : Mem) (e₀ : ℕ) (init : State)
    (past : Prop) (V : Tape n → Channel sz (K × Coord))
    (endrun : ∀ t, run (config game) ((V t).proj P.x frame pg es rel).player n L init = pure init)
    (empty : ∀ t, (V t).prefixOf P.x frame
      (fun z => digestAt init.core z.1 z.2) (signedAt init.core) n pg es rel L = []) :
    pathAvgExt P pg game C L es rel m₀ e₀ init past V ≤
      reserve (price game C) (n + e₀) (past ∨ seenMain game.covered C init) := by
  unfold pathAvgExt
  rw [← avg_const (fair n) (reserve (price game C) (n + e₀) (past ∨ seenMain game.covered C init))]
  apply avg_mono
  intro t
  unfold path EV
  rw [endrun, expectedValue_pure, empty]
  have hn (i : Fin n) : (traceChoices P n t (fun j => ([] : States sz K)[j.val]?) m₀ e₀ i).rate =
        ⟨0, 0, 0⟩ ∧
      ∀ z, ¬ (traceChoices P n t (fun j => ([] : States sz K)[j.val]?) m₀ e₀ i).mark z := by
    unfold traceChoices
    simp only [List.getElem?_nil]
    exact ⟨(P.idle_none _ _).1, (P.idle_none _ _).2.1⟩
  have hf (i : Fin n) :
      (traceChoices P n t (fun j => ([] : States sz K)[j.val]?) m₀ e₀ i).rate.fee = 0 := by
    rw [(hn i).1]
  have hP : (past ∨ ∃ i, (traceChoices P n t (fun j => ([] : States sz K)[j.val]?) m₀ e₀ i).mark (t i)) ∨
      seenMain game.covered C init ↔ (past ∨ seenMain game.covered C init) := by
    constructor
    · rintro ((h | ⟨i, h⟩) | h)
      · exact Or.inl h
      · exact ((hn i).2 _ h).elim
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  unfold finalPayExt
  simp only [hf, Rat.cast_zero, ENNReal.ofReal_zero, Finset.sum_const_zero, zero_add]
  by_cases hq : past ∨ seenMain game.covered C init
  · rw [if_pos (hP.mpr hq),
      show reserve (price game C) (n + e₀) (past ∨ seenMain game.covered C init) =
        fullCost (price game C) (n + e₀) from if_pos hq]
    have h : 0 ≤ floorQ * ((n + e₀ : ℕ) : ℚ) := mul_nonneg floor_nonneg (Nat.cast_nonneg _)
    unfold fullCost
    apply ENNReal.one_le_ofReal.mpr
    rw [← Rat.cast_one, Rat.cast_le]
    exact le_add_of_nonneg_left h
  · rw [if_neg (fun h => hq (hP.mp h))]
    exact bot_le

theorem bounded_ext (P : ExtPolicy sz K Mem) (game : Game _root_.Alias29.Digest.Answer)
    (C : List _root_.Alias29.Digest.Answer) (quiet : game.oth = pure false) (n : ℕ) :
    BoundedExt P game C n := by
  induction n with
  | zero =>
    intro t L es rel m₀ e₀ init past V _
    apply stopped_pay_ext
    · intro d
      cases ((V d).proj P.x frame t es rel).player <;> rw [run] <;> simp
    exact fun _ => rfl
  | succ n ih =>
    intro t L es rel m₀ e₀ init past U ok
    cases t with
    | done => exact stopped_pay_ext P _ game C L es rel m₀ e₀ init past U (fun _ => rfl) (fun _ => rfl)
    | ask q k =>
      cases e : frame q with
      | none => exact other_bound_ext P game C L es rel m₀ e₀ init past U quiet ih ok q k e
      | some p =>
        rcases p with ⟨x, m⟩
        exact hash_bound_ext P game C L es rel m₀ e₀ init past U ih ok q k e
    | sign m k =>
      cases L with
      | zero => exact stopped_pay_ext P _ game C 0 es rel m₀ e₀ init past U (fun _ => rfl) (fun _ => rfl)
      | succ L => exact issue_bound_ext P game C L es rel m₀ e₀ init past U ih ok m k

theorem fixed_pay_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ)
    (V : Tape n → Channel sz (K × Coord)) (row : Row)
    (safe : pg.Safe L) (quiet : game.oth = pure false) (timed : Timed V 0) :
    FixedLists (fair n) game (fun t => ((V t).project P.x pg [] (fun _ => false)).player)
      n L row (fun t => rewardExt P pg t (V t)) := by
  intro b e _ _
  let y : State := initSt b e
  have bound := bounded_ext P game (b ++ e) quiet n pg L [] (fun _ => false) P.initMem 0 y False V timed
  have he : ¬ seenMain game.covered (b ++ e) y := by simp [y, initSt, seenMain, emptyCore]
  rw [reserve, if_neg (by simp [he])] at bound
  refine le_trans ?_ bound
  unfold pathAvgExt
  apply avg_mono
  intro t
  unfold path EV
  apply expectedValue_mono
  intro z
  exact (active_eq_ext P pg t (V t) game L b e safe z).symm.le

theorem posted_pay_ext (P : ExtPolicy sz K Mem) (pg : Raw sz Bool)
    (game : Game _root_.Alias29.Digest.Answer) {n : ℕ} (L : ℕ)
    (V : Tape n → Channel sz (K × Coord)) (row : Row)
    (safe : pg.Safe L) (quiet : game.oth = pure false) (timed : Timed V 0)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer))
    (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    let AA := fun t => ((V t).project P.x pg [] (fun _ => false)).player
    let RR := fun t => rewardExt P pg t (V t)
    avg (fair n) (fun t => tables game dd (AA t) n L (RR t)) ≤
      avg (fair n) (Stopped.Reader.posted game AA n L row) := by
  intro AA RR
  exact averaged _ _ _ _ _ _ _ _ eq (fixed_pay_ext P pg game L V row safe quiet timed)

#print axioms stepState_succ_lt
#print axioms stepState_succ_ge
#print axioms stepState_shift
#print axioms traceChoices_zero
#print axioms traceChoices_succ
#print axioms final_front_ext
#print axioms expose_ext
#print axioms avg_convex
#print axioms fresh_move_ext
#print axioms by_digest_ext
#print axioms issue_bound_ext
#print axioms hash_bound_ext
#print axioms other_bound_ext
#print axioms stopped_pay_ext
#print axioms bounded_ext
#print axioms fixed_pay_ext
#print axioms posted_pay_ext
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
