import Uniform2752ReaderMarkerQuery

/-! First differences of the two walks are fresh queries. If their
middle decoder points to the witnessed place, either that place
has a serviced hit or the real padding interval transfers intact. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open _root_.Alias29.Contest
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {sz : Sizes} {K V P : Type}
    (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (md : MData V) (hid : History sz → V → Prop) (place : Query → P)

def OnlyMiddle (a : P) (n : ℕ) : Prop :=
  ∀ i < n, (∀ j ≤ i, real pg sk h p t j = Run p t x j) →
    (∀ m k es rel, Run p t x i = ((Raw.sign m k,es),rel) →
      ¬ Diff pg sk h p t x ((Raw.sign m k,es),rel)) ∧
    ∀ q k es rel, Run p t x i = ((Raw.ask q k,es),rel) → cached q es = none →
    Diff pg sk h p t x ((Raw.ask q k,es),rel) →
    place q = a ∧ ∃ r, md.decode q = some r ∧ md.Hit hid es r

theorem through {n : ℕ} {a : P}
    (only : OnlyMiddle pg sk h p t x md hid place a n)
    (clean : ∀ i < n, middlePlace p t x md hid place i ≠ some a) :
    ∀ j ≤ n, real pg sk h p t j = Run p t x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases first_diff pg sk h p t x j with e | ⟨i,lt,eq,diff⟩
    · exact e
    have hi := lt_of_lt_of_le lt hj
    have localStep := only i hi (fun l hl => ih l (by omega) (by omega))
    rcases hs : Run p t x i with ⟨⟨raw,es⟩,rel⟩
    rw [hs] at diff
    cases raw with
    | done b => exact (diff_done pg sk h p t x diff).elim
    | sign msg k => exact (localStep.1 msg k es rel hs diff).elim
    | ask q k =>
      have fresh := diff_ask pg sk h p t x (eq.trans hs) diff
      obtain ⟨idp,r,dec,hit⟩ := localStep.2 q k es rel hs fresh diff
      have ask : Ask p t x i q es := ⟨k,rel,hs⟩
      have mid : Mid p t x md hid i := ⟨q,es,r,ask,fresh,dec,hit⟩
      exact (clean i hi ((middle_identified p t x md hid place ask mid).trans
        (congrArg some idp))).elim

def RealBlock (lo : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < lo + 3115008 →
    ∃ k es rel, real pg sk h p t i = ((Raw.ask starQuery k,es),rel)

theorem block_or_hit {N lo : ℕ} {a : P} (fit : lo + 3115008 ≤ N)
    (only : OnlyMiddle pg sk h p t x md hid place a (lo + 3115008))
    (pad : RealBlock pg sk h p t lo) :
    (∃ i : Fin N, middlePlace p t x md hid place i.val = some a) ∨
      ∀ i : Fin N, lo ≤ i.val → i.val < lo + 3115008 → Star p t x i.val := by
  by_cases hit : ∃ i : Fin N, middlePlace p t x md hid place i.val = some a
  · exact .inl hit
  refine .inr fun i lower upper => ?_
  have clean (j : ℕ) (lt : j < lo + 3115008) :
      middlePlace p t x md hid place j ≠ some a :=
    fun e => hit ⟨⟨j,lt_of_lt_of_le lt fit⟩,e⟩
  have eq := through pg sk h p t x md hid place only clean i.val upper.le
  obtain ⟨k,es,rel,e⟩ := pad i.val lower upper
  exact ⟨es,k,rel,eq.symm.trans e⟩

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Marker
