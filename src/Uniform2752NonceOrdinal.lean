import Uniform2752NonceTrialPaid

/-! Actual prior issue count in the padded walk. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
open CappedWriter (issues)
open ReaderService (pad_safe)

theorem residual (i : ℕ) :
    ∃ l, realOrdinal w i + l = 2^40 ∧
      (real programs w.sk w.h w.p w.tree i).1.1.Safe l := by
  induction i with
  | zero =>
    refine ⟨2^40,rfl,?_⟩
    exact pad_safe starQuery 3115008 w.raw
      (under_safe programs w.c w.adv w.pk (w.Q-2) (2^40) (.inl rfl))
  | succ i ih =>
    obtain ⟨l,eq,safe⟩ := ih
    unfold realOrdinal at eq ⊢
    rw [real_succ]
    generalize real programs w.sk w.h w.p w.tree i = s at eq safe ⊢
    rcases s with ⟨⟨raw,es⟩,rel⟩
    cases raw with
    | done b => exact ⟨l,eq,safe⟩
    | ask q k => exact ⟨l,eq,safe (w.h q)⟩
    | sign m k =>
      cases l with
      | zero => exact False.elim safe
      | succ l =>
        refine ⟨l,?_,safe (evalWithAnswerFn w.h (programs .sign (w.sk,m)))⟩
        change issues es + 1 + l = 2^40
        change issues es + (l+1) = 2^40 at eq
        omega

theorem signRoom {i : ℕ} (sg : realSign w i) : realOrdinal w i < 2^40 := by
  obtain ⟨l,eq,safe⟩ := residual w i
  obtain ⟨m,k,es,rel,e⟩ := sg
  rw [e] at safe
  cases l with
  | zero => exact False.elim safe
  | succ l => omega

theorem ordinalMono : Monotone (realOrdinal w) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold realOrdinal
  rw [real_succ]
  generalize real programs w.sk w.h w.p w.tree i = s
  rcases s with ⟨⟨raw,es⟩,rel⟩
  cases raw with
  | done b => exact le_rfl
  | ask q k => exact le_rfl
  | sign m k => exact Nat.le_succ (issues es)

theorem signBefore {i j : ℕ} (lt : i < j) (sg : realSign w i) :
    realOrdinal w i < realOrdinal w j := by
  apply lt_of_lt_of_le _ (ordinalMono w (show i+1 ≤ j from lt))
  obtain ⟨m,k,es,rel,e⟩ := sg
  unfold realOrdinal
  rw [real_succ,e]
  exact Nat.lt_succ_self (issues es)

#print axioms residual
#print axioms signRoom
#print axioms ordinalMono
#print axioms signBefore
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
