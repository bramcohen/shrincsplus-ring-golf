import Uniform2754ChainLateProofDpCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n : ℕ}
open CensusDp

variable (j t : ℕ) (rate : ℕ → ℕ → Bool → ℚ) (h : Hist) (i m : ℕ)
    (f : Output → ℚ) (C used : Finset (Fin n)) (c : Bool)

theorem fund_route {D E : Type} (R : D → E → Prop) (cost : E → ℚ) (U : Finset D) (w : ℚ)
    (O : Finset (Fin n)) (T : Action n → D → Prop)
    (part : ∀ act, Funds R cost U w (T act) (act.charge j t rate h i m f C used c))
    (cover : ∀ d ∈ U, actionOffered T c t h i m C O j d) :
    Pays R cost U (w * laneChoices j t rate h i m f (poolSet C O) used) := by
  refine fund_choices j t rate h i m f (poolSet C O) used (T .idle) (singles T)
    (doubles T c) ?_ ?_ ?_ cover
  · intro allow
    rw [←idle_charge j t rate h i m f C used c allow]
    exact part .idle
  · intro a ha _
    unfold directLanes
    dsimp only
    refine Funds.sum (poolSet C O a) (fun l => singles T a l) _ ?_
    intro l ml
    have eq := addition_of_mem C ha ml
    refine fund_direct (fun center hit => T (.single l center hit)) _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l true true)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l false true)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l false false)
    · simpa [Action.charge,Action.actionRate,Action.output,Action.extraLive,Action.code,
        Action.newCount,Action.nextPair,Action.hasExtra,Action.active,directMultiplier,eq]
        using part (.single l true false)
  · intro a ha _ b hb _
    refine fund_pair j t rate h i m f (poolSet C O) used a b (doubles T c a b) ?_
    intro l ml q mq
    have paid := part (.duo (orderedPair c l q))
    rw [duo_charge,addition_of_mem C ha ml,addition_of_mem C hb (mem_erase.mp mq).2] at paid
    exact paid

#print axioms fund_route
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
