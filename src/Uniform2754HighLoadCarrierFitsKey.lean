import Uniform2754HighLoadCarrierFits
import Uniform2754HighLoadCarrierKey
/-
  `fits_of_event` with the `key` hypothesis discharged.

  `fits_of_event` (Fits §9) takes `key` as a hypothesis.  `CarrierKey.key_of`
  (Uniform2754HighLoadCarrierKey.lean) derives exactly that `key`, given the lane/goal
  date-36 alignments `al`/`ag` (and `B ≤ 36`).  Here those alignments are the Fits §5
  lemmas `lane_copies`/`goal_copies` at `t = 36`, with `z = (Event.path k xt).site (B i)`,
  the carrier lanes `play ∘ seedsOf (B i) b vs` (each `play (seedsOf … j)` is `simulated
  (B i) (turnTape (b j)) (vs j)`, lane_copies' output) and the goal `goal (B i) (turnTape xt)`;
  their side inputs are the same ones `ends_of_pinned`/`offered_of_event` already use:
  `(cf j).1` (contact), `exposes_turn …` (the `exposes` conditions), `fc_land (cf j) h26`
  (`B i + lag ≤ 36`), `B i ≤ 36`, `36 < 46`.

  So `fits_of_event'` has exactly `fits_of_event`'s hypotheses MINUS `key`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent

/-- **`fits` with `key` discharged.**  `fits_of_event`'s hypotheses minus `key`, which is
supplied by `CarrierKey.key_of` from `lane_copies`/`goal_copies` at date 36. -/
theorem fits_of_event' {J : Type} [Fintype J] {n s q f : ℕ} {k : Fin 3} {xt : Ticket}
    {b : Bucket n} {vs : Fin n → Role}
    (S : J → Fin n → Finset Seed) (D : J → Finset (Teams n)) (H : J → Fin n → Bool)
    (B : J → ℕ) (i : J) (cBase : ℕ)
    (h4 : s%4=0) (hs : s≤ 36) (hB : B i≤ s) (h26 : B i≤ 26)
    (cf : ∀ j,firstContact k (B i) xt (b j) (vs j)) (h : Event.regular k b xt)
    (hot : H i=fun j => live (play (seedsOf (B i) b vs j)) (goal (B i) (turnTape xt)) s)
    (dom : ∀ T,Plan.pinned36 k xt b T → ∃ e∈D i,e.all=T ∧
      e.live=central (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) 36 T)
    (pool : ∀ j,seedsOf (B i) b vs j∈S i j) (hcn : cBase< n) :
    (⟨i,(roundOf (B i) b xt vs,cBase+n*ownerCode (b,xt))⟩ : Σ _ : J,Round n × ℕ) ∈
      Forest.Physical.CarrierBridge.entries S (fun i z => allEvent (D i) s (B i) q f (datesFrom s) (H i) z)
        (fun _ => n*64^(n+1)) :=
  fits_of_event S D H B i cBase h4 hs hB h26 cf h hot dom
    (CarrierKey.key_of (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) (by omega)
      (fun j => lane_copies (cf j).1 (exposes_turn (cf j).1.2.2 (cf j).1.1.2.1)
        (fc_land (cf j) h26) (by omega))
      (goal_copies (r := (turnTape xt,fun i => turnTape (b i))) k
        (exposes_turn (readBitsOk xt (B i) (46-(B i))).2
          (by rw [(readBitsOk xt (B i) (46-(B i))).1];omega)) (by omega) (by omega)))
    pool hcn

#print axioms fits_of_event'
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
