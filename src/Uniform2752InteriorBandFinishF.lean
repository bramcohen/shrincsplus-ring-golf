import Uniform2752InteriorBandFinishRuntime
import Uniform2752InteriorBandFlagSite
import Uniform2752InteriorBandReuse

/-! Reuse eight-flag words and the packed guard. See InteriorFinish2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransportCheck Uniform2752InteriorBandTransportCheckG
set_option autoImplicit false

theorem guardAmount_eq (v : Cache.Donors) (f : Nat) :
    guardAmount v f = reuse v 44 11 f true := rfl

theorem guard44_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (f : Nat)
    (hg : I.tables true = FG) :
    guard44 K I v f = siteT K I T v 44 11 f true := by
  unfold guard44 siteT
  rw [guardAmount_eq,reuse_eq,hg]
  rfl

theorem finishFT_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors)
    (charges : List (List (Nat × Nat))) (hg : I.tables true = FG) :
    finishFT K I T v charges = finishT K I T v charges := by
  simp only [finishFT,finishT,flagSite_eq,siteF_eq,guard44_eq K I T v _ hg]

theorem finishF_eq (K : Consts) (I : Inputs) (v : Cache.Donors) (charges : List (List (Nat × Nat)))
    (hn : I.tables false = FN) (hg : I.tables true = FG) :
    finishF K I v charges = finish K I v charges := by
  rw [finishF,finishFT_eq K I _ v charges hg,finishT_eq K I v charges hn]

#print axioms guard44_eq
#print axioms finishFT_eq
#print axioms finishF_eq
end Uniform2752InteriorBandRates
