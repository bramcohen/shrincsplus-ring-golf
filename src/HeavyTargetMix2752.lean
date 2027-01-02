import HeavyTargetRates2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange
variable (v : Data) (j t : ℕ)

def conditional (P : Values) (x : Bits 7) :=
  baseAt v x * P empty empty + ∑ z : Fin 11, ∑ i : Fin 4,
    (freeAt v j (time z i) x * P (atOne z none) (atOne z (some i)) +
     forceAt v j (time z i) x * P (atOne z (some i)) (atOne z none))

theorem conditional_avg (P : Values) : avg (conditional v j P) = mix v j P := by
  unfold conditional mix
  rw [avgPlus,right_avg,base_avg,avgSeries]
  apply congrArg (normal v * P empty empty + ·)
  refine sum_congr rfl fun z _ => ?_
  rw [avgSeries]
  refine sum_congr rfl fun i _ => ?_
  rw [avgPlus,right_avg,right_avg,free_avg,force_avg]

theorem target_avg (k : Fin 3) (hj : j < 36) (P : Values) :
    (avg fun x : Core k => conditional v j P (take j hj x.2)) = mix v j P :=
  (core_mean k j hj (conditional v j P)).trans (conditional_avg v j P)

theorem assigned (k : Fin 3) (hj : j < 36) (l : Timeline) (q : ℕ)
    (G : ℚ) (P : Values) (B : Core k → ℚ)
    (point : ∀ x, B x ≤ conditional v j P (take j hj x.2))
    (groups : ∀ f a, used v j f a →
      Groups v k j l f a (P f a) (initial k q (l 0).fromState * G)) :
    Assigned v k j l q (avg B) G :=
  ⟨P,(avgMono point).trans_eq (target_avg v j k hj P),groups⟩

end Target

#print axioms Target.conditional_avg
#print axioms Target.target_avg
#print axioms Target.assigned
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
