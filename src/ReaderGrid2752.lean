import ReaderGateOff2752

/-! The usable-subtype hypotheses of `installedPath2752` (R10), supplied from the R7 and R9 pieces.

* `cnt_four` (proved): an indexed input event of the four-family gate is a deep or quarter hit, a
  middle hit or an upper hit (the recorded family has none), so
  `ind (∃ i < N, InputEvent i) ≤ ind D₀ + ind M + ind A` for the three hit indicators.
* `gridDest`, `gridService`, `gridIE`: on each usable exterior, one deep rule `Δω ω`, tape `dω ω`,
  tree and labeling shared by the whole pair grid, and a gate `G ω a s` per pair (its own table
  and completion) with `G.Δ = Δω ω` and `G.sk = key a s`.
* `coupled_grid` (proved): R10's `coupled` from `coupledFour2752_off` at every pair.
* `installedPath2752_gates`: `installedPath2752` with `coupled`, `split`, `descent` and `cnt`
  supplied: `split` by `signSplitKG_launch` (`lastWriter`, `fits`), `descent` by `descentK_reader`
  (`StepsOff` on the actual list, `signal`), `cnt` by `cnt_four`.  The launch event enters `I`
  through `hIL : ILaunch → I`.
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

section hits
variable (Δ : Deep sz K) (x : K × Coord → Label) {n : ℕ} (t : Raw sz Bool) (d : Tp n)

def HitDQ (Q : QData) (zavail : History sz → Loc → Bool) (i : ℕ) : Prop :=
  DeepEvent Δ x t d i ∨ ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz)
    (rel : K × Coord → Bool), ∃ r, Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧
    cached q es = none ∧ Q.decode q = some r ∧ Q.Hit zavail es r

def HitMid {V : Type} (M : MData V) (hid : History sz → V → Prop) (i : ℕ) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool), ∃ r,
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
    M.decode q = some r ∧ M.Hit hid es r

def HitUp (U : UData sz) (i : ℕ) : Prop :=
  ∃ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
    Run ((schema Δ).service d) t x i = ((Raw.ask q k, es), rel) ∧ cached q es = none ∧
    q ∈ U.cells ∧ U.Hit es q

theorem ind_le_one_of (P Q : Prop) (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  by_cases hp : P
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split <;> norm_num

/-- The indexed input event of the four-family gate splits into the three paid hits. -/
theorem cnt_four (U : UData sz) {V : Type} (R : RData) (Q : QData)
    (zavail : History sz → Loc → Bool) (M : MData V) (hid : History sz → V → Prop) (vs : VarSel M)
    (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M) (pl : PhysLive U) (N : ℕ) :
    ind (∃ i < N, InputEvent Δ x t d
        (OtherEvent (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ x t d) i) ≤
      ind (∃ i < N, HitDQ Δ x t d Q zavail i) + ind (∃ i < N, HitMid Δ x t d M hid i) +
        ind (∃ i < N, HitUp Δ x t d U i) := by
  have n1 := ind_nn (∃ i < N, HitDQ Δ x t d Q zavail i)
  have n2 := ind_nn (∃ i < N, HitMid Δ x t d M hid i)
  have n3 := ind_nn (∃ i < N, HitUp Δ x t d U i)
  by_cases e : ∃ i < N, InputEvent Δ x t d
      (OtherEvent (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ x t d) i
  · rw [ind_one e]
    obtain ⟨i, hi, ev⟩ := e
    rcases ev with de | oe
    · rw [ind_one ⟨i, hi, .inl de⟩]; linarith
    · obtain ⟨q, k, es, rel, hz, cn, h3⟩ :=
        other_event_cases4 (K := K) U R Q zavail M hid vs fi vo un pl Δ x t d i oe
      rcases h3 with ⟨r, dc, hit⟩ | ⟨r, dc, hit⟩ | ⟨m, hit⟩
      · rw [ind_one ⟨i, hi, .inr ⟨q, k, es, rel, r, hz, cn, dc, hit⟩⟩]; linarith
      · rw [ind_one (show ∃ i < N, HitMid Δ x t d M hid i from
          ⟨i, hi, q, k, es, rel, r, hz, cn, dc, hit⟩)]; linarith
      · rw [ind_one (show ∃ i < N, HitUp Δ x t d U i from
          ⟨i, hi, q, k, es, rel, hz, cn, m, hit⟩)]; linarith
  · unfold ind at *
    rw [if_neg e]
    linarith

end hits

section grid
variable {V : Type} {Ω : Type} {N : ℕ} (Δω : Ω → Deep sz K) (dω : Ω → Tp N)
  (tω : Ω → Raw sz Bool) (xω : Ω → K × Coord → Label)
  (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)

def gridDest (ω : Ω) (a s : Fin (2^128)) : Hash :=
  destS (schema (Δω ω)) (N0 (Δω ω) (N1 (G ω a s).fams)) (tω ω) (xω ω) (key a s) (G ω a s).T (dω ω)

def gridService (ω : Ω) : Service sz (K × Coord) := (schema (Δω ω)).service (dω ω)

def gridIE (ω : Ω) (a s : Fin (2^128)) : ℕ → Prop :=
  InputEvent (Δω ω) (xω ω) (tω ω) (dω ω) (OtherEvent (G ω a s).fams (Δω ω) (xω ω) (tω ω) (dω ω))

theorem coupled_grid (pg : Programs sz) (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω)
    (hk : ∀ ω a s, (G ω a s).sk = key a s) (ω : Ω) (a s : Fin (2^128)) :
    Coupled pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) (xω ω)
      (gridIE Δω dω tω xω G ω a s) N := by
  have c := coupledFour2752_off (G ω a s) (xω ω) (tω ω) (dω ω) pg
  rw [hΔ ω a s, hk ω a s] at c
  exact c

end grid

theorem signSplitKG_mono (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (w : RunState sz (K × Coord) → ℚ) (Keep : Prop) (InputEvent : ℕ → Prop) {F F' H : Prop}
    (n : ℕ) (m : F → F') (sp : SignSplitKG pg sk h p t x w Keep InputEvent F H n) :
    SignSplitKG pg sk h p t x w Keep InputEvent F' H n :=
  fun a b c d e => (sp a b c d e).imp_left m

set_option exponentiation.threshold 1600 in
/-- **R10 with the usable-subtype hypotheses supplied.** -/
theorem installedPath2752_gates {V : Type} {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (N : ℕ)
    (pg : Programs sz)
    (X : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp N) (tω : {ω // Us ω} → Raw sz Bool)
    (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateOff sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (D0 M A H0 Z Hu T Kc star : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ) (Jx : Ω₀ → ℚ) (ε : ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    -- the sign branch (R9)
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) (xω ω)
          (Run (gridService Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      ∀ i < N, IsSign (gridService Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) N (gridIE Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    -- the verification branch (R9)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDest Δω dω tω xω G ω a s)
      (gridService Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIE Δω dω tω xω G ω a s)
      (IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N) False (I ω.1 a s ∨ L ω.1 a s) False
      (η ω.1 a s) P (xsA ω a s) (yA ω a s) N)
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridService Δω dω ω) (tω ω) (xω ω) N →
      (¬ ∃ j < N, gridIE Δω dω tω xω G ω a s j) →
      (∀ i ≤ N, real pg (key a s) (gridDest Δω dω tω xω G ω a s) (gridService Δω dω ω) (tω ω) i =
          Run (gridService Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    -- the paid hits (cnt)
    (hD0 : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤ D0 ω.1 a s)
    (hM : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤ M ω.1 a s)
    (hA : ∀ (ω : {ω // Us ω}) a s,
      ind (∃ i < N, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤ A ω.1 a s)
    (hJ : ∀ ω : {ω // Us ω},
      (J (states (xω ω) (gridService Δω dω ω) (tω ω) N) : ℚ) ≤ Jx ω.1)
    (d0 : ∀ ω a s, 0 ≤ D0 ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s) (a0 : ∀ ω a s, 0 ≤ A ω a s)
    (z0 : ∀ ω a s, 0 ≤ Z ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
      Hu ω a s + Short2755.Windows.floorQ * star ω a s ≤ T ω a s)
    (hε : (Fintype.card {ω // ¬ Us ω} : ℚ) = ε * Fintype.card Ω₀)
    (hIb : ∀ ω, (∑ a, ∑ s, ind (I ω a s)) ≤ ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ a, ∑ s, Kc ω a s)
    (hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) +
        3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Us ω))
    (hLb : ∀ ω, (∑ a, ∑ s, ind (L ω a s)) ≤
      ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * (6 * N * Short2755.Windows.floorQ^2)) :
    (∑ ω, ∑ a, ∑ s, X ω a s) ≤
      (Fintype.card {ω // ¬ Us ω} : ℚ) * (2^128 * 2^128) +
        (∑ ω, ∑ a, ∑ s, (T ω a s + ind (η ω a s))) +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * launchDelta ε +
        ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) * (6 * N * Short2755.Windows.floorQ^2) := by
  refine installedPath2752 Us N pg X x1 (gridDest Δω dω tω xω G) (gridService Δω dω) tω xω
    Keep I L η (gridIE Δω dω tω xω G) P y D0 M A H0 Z Hu T Kc star Jx ε hX
    (coupled_grid Δω dω tω xω G pg hΔ hk) ?_ ?_ ?_ hJ d0 m0 a0 z0 j0 eD eM eA budget hε hIb hKb hLb
  · intro ω a s
    exact signSplitKG_mono _ _ _ _ _ _ _ _ _ N (hIL ω a s)
      (signSplitKG_launch pg (key a s) _ _ (tω ω) (xω ω) N _ _ (Active ω a s) (Fits ω a s)
        (lastWriter ω a s) (fits ω a s))
  · intro ω a s
    exact descentK_reader pg (key a s) _ _ (tω ω) (xω ω) N _ _ _ _ _ P (xsA ω a s) (yA ω a s) y
      (so ω a s) (signal ω a s)
  · intro ω a s
    have c := cnt_four (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U (G ω a s).R (G ω a s).Q
      (G ω a s).zavail (G ω a s).M (G ω a s).hid (G ω a s).vs (G ω a s).fi (G ω a s).vo
      (G ω a s).un (G ω a s).pl N
    have := hD0 ω a s
    have := hM ω a s
    have := hA ω a s
    unfold gridIE
    linarith

#print axioms cnt_four
#print axioms coupled_grid
#print axioms installedPath2752_gates
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
