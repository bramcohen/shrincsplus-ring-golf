import ReaderGate2752
import Uniform2752DescentAssembly
import Uniform2752ReaderGuards

/-! The R9 inputs of the reader (LeanRemaining2752.md row R9, ReaderGuards2752.md §§3–4).

* `prefix_agree` (proved): agreement of the real and service walks at step `i` gives agreement at
  every earlier step.  Each live step prepends exactly one history entry, and the release merges
  coincide by definition.
* `signSplitKG_reader`: `SignSplitKG` at weight one, FirstInactiveIssue `I` and HigherUnavailable
  `False`.  It uses two named inputs on `G` = Keep, no genuine list hit, no indexed input:
  `lastWriter` (an active sign at an agreed prefix has the same reply) and `earliestI` (the
  earliest inactive sign at an agreed prefix gives `I`).  `Nat.find` picks the earliest
  inactive sign.
* `ILaunch`, `signSplitKG_launch`: with `I` the launch event of Launch price §3.1 as defined
  here, `earliestI` is proved; only `lastWriter` and the call-floor fit `fits` remain.
* `descentK_reader`: `DescentK` at the reader arguments with the **empty** list, from the M6
  interface `StepsOff` at the actual list and reply, and `signal` (a digest event on the actual
  list under `G` and full agreement is a core signal `η`).
* `residual_blocks`: `residual_sum` on `Ω₀ × Fin H × Fin H` as nested sums, from per-exterior
  block bounds.  The unusable mass enters only through `ε · |Ω₀| = |{¬ Us}|`.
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




variable {sz : Sizes} {K : Type} (pg : Programs sz) (sk : SecretKey) (h : Hash)
  (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

theorem run_succ (j : ℕ) : Run p t x (j+1) = (p.machine t).step x (Run p t x j) := rfl

theorem real_succ (j : ℕ) : real pg sk h p t (j+1) = follow pg sk h p (real pg sk h p t j) := by
  unfold real
  exact walk_step pg sk h p _ j

theorem hist_follow (z : RunState sz (K × Coord)) : z.1.2 <:+ (follow pg sk h p z).1.2 := by
  rcases z with ⟨⟨a, es⟩, rel⟩
  cases a with
  | done b => exact List.suffix_refl _
  | ask q k => exact List.suffix_cons _ _
  | sign m k => exact List.suffix_cons _ _

theorem hist_step (z : RunState sz (K × Coord)) : z.1.2 <:+ ((p.machine t).step x z).1.2 := by
  rcases z with ⟨⟨a, es⟩, rel⟩
  cases a with
  | done b => exact List.suffix_refl _
  | ask q k => exact List.suffix_cons _ _
  | sign m k => exact List.suffix_cons _ _

theorem step_len (z : RunState sz (K × Coord)) :
    (follow pg sk h p z).1.2.length = ((p.machine t).step x z).1.2.length := by
  rcases z with ⟨⟨a, es⟩, rel⟩
  cases a with
  | done b => rfl
  | ask q k => rfl
  | sign m k => rfl

theorem step_det (z : RunState sz (K × Coord))
    (e : (follow pg sk h p z).1.2 = ((p.machine t).step x z).1.2) :
    follow pg sk h p z = (p.machine t).step x z := by
  rcases z with ⟨⟨a, es⟩, rel⟩
  cases a with
  | done b => rfl
  | ask q k =>
    obtain ⟨r, hr⟩ : ∃ r, (p.machine t).step x ((Raw.ask q k, es), rel) =
        ((k r, Event.read q r :: es), fun i => rel i || p.offer (Raw.ask q k, es) i) := ⟨_, rfl⟩
    rw [hr] at e ⊢
    change ((k (h q), Event.read q (h q) :: es), fun i => rel i || p.offer (Raw.ask q k, es) i) = _
    change Event.read q (h q) :: es = Event.read q r :: es at e
    injection e with e1 _
    injection e1 with _ e2
    rw [e2]
  | sign m k =>
    obtain ⟨r, hr⟩ : ∃ r, (p.machine t).step x ((Raw.sign m k, es), rel) =
        ((k r, Event.issue m r :: es), fun i => rel i || p.offer (Raw.sign m k, es) i) := ⟨_, rfl⟩
    rw [hr] at e ⊢
    change ((k (evalWithAnswerFn h (pg .sign (sk, m))),
      Event.issue m (evalWithAnswerFn h (pg .sign (sk, m))) :: es),
        fun i => rel i || p.offer (Raw.sign m k, es) i) = _
    change Event.issue m (evalWithAnswerFn h (pg .sign (sk, m))) :: es = Event.issue m r :: es at e
    injection e with e1 _
    injection e1 with _ e2
    rw [e2]

theorem real_suffix {j i : ℕ} (hj : j ≤ i) :
    (real pg sk h p t j).1.2 <:+ (real pg sk h p t i).1.2 := by
  induction i, hj using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ i _ ih => rw [real_succ]; exact ih.trans (hist_follow pg sk h p _)

theorem run_suffix {j i : ℕ} (hj : j ≤ i) : (Run p t x j).1.2 <:+ (Run p t x i).1.2 := by
  induction i, hj using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ i _ ih => rw [run_succ]; exact ih.trans (hist_step p t x _)

theorem suffix_eq {α : Type} {l a b : List α} (ha : a <:+ l) (hb : b <:+ l)
    (e : a.length = b.length) : a = b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact (List.append_inj' (hu.trans hv.symm) e).2

/-- Agreement at step `i` gives agreement at every earlier step. -/
theorem prefix_agree {i : ℕ} (e : real pg sk h p t i = Run p t x i) :
    ∀ j ≤ i, real pg sk h p t j = Run p t x j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have z := ih (by omega)
    have a1 := real_suffix pg sk h p t hj
    have a2 := run_suffix p t x hj
    rw [real_succ, z] at a1 ⊢
    rw [run_succ] at a2 ⊢
    rw [← e] at a2
    exact step_det pg sk h p t x _ (suffix_eq a1 a2 (step_len pg sk h p t x _))

/-- The step at `i` of the service walk is a sign. -/
def IsSign (i : ℕ) : Prop := ∃ m k es rel, Run p t x i = ((Raw.sign m k, es), rel)

/-- **R9, the sign branch.** -/
theorem signSplitKG_reader (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (I : Prop)
    (Active : ℕ → Prop)
    (lastWriter : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h p t i = Run p t x i → IsSign p t x i → Active i →
        ¬ Diff pg sk h p t x (Run p t x i))
    (earliestI : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h p t i = Run p t x i → IsSign p t x i → ¬ Active i →
        (∀ j < i, IsSign p t x j → Active j) → I) :
    SignSplitKG pg sk h p t x (fun _ => 1) Keep InputEvent I False n := by
  intro kp _ ig ie rs
  obtain ⟨i, hi, ag, d, m, k, es, rel, hs⟩ := rs
  have sg : IsSign p t x i := ⟨m, k, es, rel, hs⟩
  have na : ¬ Active i := fun a => lastWriter kp ig ie i hi ag sg a d
  classical
  have ex : ∃ j, j < n ∧ IsSign p t x j ∧ ¬ Active j := ⟨i, hi, sg, na⟩
  have le := Nat.find_min' ex ⟨hi, sg, na⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  refine .inl (earliestI kp ig ie _ h1 (prefix_agree pg sk h p t x ag _ le) h2 h3 ?_)
  intro j hj sj
  by_contra c
  exact Nat.find_min ex hj ⟨by omega, sj, c⟩

/-- The launch event `I` of Launch price §3.1: the first sign with an inactive issuing place, at an
agreed prefix, with no indexed input before it and its `B` inserted asks in place (`Fits`). -/
def ILaunch (n : ℕ) (InputEvent : ℕ → Prop) (Active Fits : ℕ → Prop) : Prop :=
  ∃ i < n, real pg sk h p t i = Run p t x i ∧ IsSign p t x i ∧ ¬ Active i ∧
    (∀ j < i, IsSign p t x j → Active j) ∧ (¬ ∃ j < i, InputEvent j) ∧ Fits i

/-- `earliestI` at `I = ILaunch`, from the call floor (row F) that places the inserted asks. -/
theorem earliestI_launch (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (Active Fits : ℕ → Prop)
    (fits : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, IsSign p t x i → Fits i) :
    Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h p t i = Run p t x i → IsSign p t x i → ¬ Active i →
        (∀ j < i, IsSign p t x j → Active j) → ILaunch pg sk h p t x n InputEvent Active Fits :=
  fun kp ig ie i hi ag sg na pre =>
    ⟨i, hi, ag, sg, na, pre, fun ⟨j, hj, e⟩ => ie ⟨j, by omega, e⟩, fits kp ig ie i hi sg⟩

/-- The sign branch at `I = ILaunch`: only `lastWriter` and the call-floor fit remain. -/
theorem signSplitKG_launch (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (Active Fits : ℕ → Prop)
    (lastWriter : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, real pg sk h p t i = Run p t x i → IsSign p t x i → Active i →
        ¬ Diff pg sk h p t x (Run p t x i))
    (fits : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      ∀ i < n, IsSign p t x i → Fits i) :
    SignSplitKG pg sk h p t x (fun _ => 1) Keep InputEvent
      (ILaunch pg sk h p t x n InputEvent Active Fits) False n :=
  signSplitKG_reader pg sk h p t x n Keep InputEvent _ Active lastWriter
    (earliestI_launch pg sk h p t x n Keep InputEvent Active Fits fits)

/-- **R9, the verification branch**, at the empty list. -/
theorem descentK_reader (n : ℕ) (Keep : Prop) (InputEvent : ℕ → Prop) (I L η : Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (xsA : List _root_.Alias29.U2754.Digest.Answer)
    (yA y : _root_.Alias29.U2754.Digest.Answer)
    (so : StepsOff pg sk h p t x (fun _ => 1) Keep InputEvent (IGen sk p t x n) False (I ∨ L)
      False η P xsA yA n)
    (signal : Keep → ¬ IGen sk p t x n → (¬ ∃ j < n, InputEvent j) →
      (∀ i ≤ n, real pg sk h p t i = Run p t x i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P xsA yA → η) :
    DescentK pg sk h p t x (fun _ => 1) Keep InputEvent (IGen sk p t x n) False (I ∨ L) False η
      P [] y n := by
  intro kp pos ig ie ag
  rcases descentK_of_steps pg sk h p t x _ _ _ _ _ _ _ _ P xsA yA n so kp pos ig ie ag with
    a | a | a | a | a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr (.inl a)))
  · exact .inr (.inr (.inr (.inl (signal kp ig ie ag a))))

theorem sum_ind_not {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) :
    (∑ ω, ind (¬ Us ω)) = (Fintype.card {ω // ¬ Us ω} : ℚ) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro ω _
  unfold ind
  by_cases hω : Us ω <;> simp [hω]

set_option exponentiation.threshold 1600 in
/-- **R9, the residual estimates**, from blocks of fixed exterior. -/
theorem residual_blocks {Ω₀ : Type} [Fintype Ω₀] (H : ℕ) (Us : Ω₀ → Prop)
    (I L : Ω₀ → Fin H → Fin H → Prop) (Kc star mid : Ω₀ → Fin H → Fin H → ℚ) (ε : ℚ) (N : ℕ)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ (H * H : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, mid ω a s) + 3115008 * 2^40 * (H * H : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤ (H * H : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, ind (residualR (I ω a s) (L ω a s))) ≤
      Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, star ω a s) +
        119808 * Short2755.Windows.floorQ * (∑ ω, ∑ a, ∑ s, mid ω a s) +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (H * H)) * (6 * N * Short2755.Windows.floorQ^2) := by
  have r := residual_sum (Z := Ω₀ × Fin H × Fin H) (fun z => I z.1 z.2.1 z.2.2)
    (fun z => L z.1 z.2.1 z.2.2) (fun z => Kc z.1 z.2.1 z.2.2) (fun z => star z.1 z.2.1 z.2.2)
    (fun z => mid z.1 z.2.1 z.2.2) ε N
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at r
  push_cast at r
  apply r
  · have s := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hIb ω
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at s
    have e : (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H / 2^1500) =
        (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H) / 2^1500 := by ring
    linarith
  · have s := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hKb ω
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_ind_not, hε] at s
    have e : (3115008 * 2^40 * ((H : ℚ) * H)) * (ε * Fintype.card Ω₀) =
        3115008 * 2^40 * ε * ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) := by ring
    linarith
  · have s := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hLb ω
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    have e : (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H * (6 * N * Short2755.Windows.floorQ^2)) =
        (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H) * (6 * N * Short2755.Windows.floorQ^2) := by ring
    linarith

#print axioms prefix_agree
#print axioms signSplitKG_reader
#print axioms descentK_reader
#print axioms signSplitKG_launch
#print axioms residual_blocks
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
