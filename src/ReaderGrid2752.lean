import ReaderGateOff2752

/-! Shared support for the population reader path. -/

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

#print axioms cnt_four
#print axioms coupled_grid
#print axioms ind_le_one_of
#print axioms signSplitKG_mono
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
