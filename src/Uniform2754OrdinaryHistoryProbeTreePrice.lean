import Uniform2754OrdinaryHistoryProbeAdaptive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
def blank : Laws n := fun _ => ⟨fun _ _ _ _ => 1,fun _ _ => 1⟩
theorem blankFee (x : Bucket n) : fee k blank x = 1 := by
  simp [fee,blank,Factors.amount,Factors.factorsAt]

def Recognizes (t : Tree n) :=
  ∀ x,outcome k j r x t = Masks.ind (deepAt j k n x r)

theorem available (hj : j<44) : ∃ t : Tree n,Recognizes k j r t := by
  obtain ⟨t,e⟩ := canDeep (n:=n) k j r hj .accept .reject
  exact ⟨t,fun x => by rw [e,outcome,outcome];rfl⟩

theorem priceTotal (f : Ticket → Tree n) (h : ∀ a,Recognizes k j a (f a)) :
    occurrenceCost (deepAt j) k n =
      Load.unitCap k * avg (fun a => price k a (f a) blank) := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply congrArg (fun z => Load.unitCap k * z)
  apply congrArg avg
  funext a
  rw [treePrice k j]
  simp only [blankFee,one_mul]
  exact congrArg avg (funext (fun x => (h a x).symm))

#print axioms priceTotal
#print axioms available
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
