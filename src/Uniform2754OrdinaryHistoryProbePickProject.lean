import Uniform2754OrdinaryHistoryProbePickFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable {n : ℕ} {A B : Chart} (u : A.D ↪ H) (t : B.D ↪ H) (labels : Fin n → H)
abbrev PairBid := Option Wide.Ticket × Option Wide.Ticket
abbrev Pick (A B : Chart) := (A.D → Wide.Ticket) × (B.D → Wide.Ticket)
def picks (A B : Chart) := Fintype.piFinset A.menu ×ˢ Fintype.piFinset B.menu
def projected (p : Pick A B) (k : Fin n) : PairBid :=
  (writeAt u p.1 (labels k),writeAt t p.2 (labels k))

theorem projectInj (early : ∀ i,∃ k,labels k=u i) (late : ∀ i,∃ k,labels k=t i) :
    Function.Injective (projected (A:=A) (B:=B) u t labels) := by
  intro p r h
  apply Prod.ext
  · funext i
    obtain ⟨k,e⟩ := early i
    have eq := congrArg Prod.fst (congrFun h k)
    simpa only [projected,e,own,Option.some.injEq] using eq
  funext i
  obtain ⟨k,e⟩ := late i
  have eq := congrArg Prod.snd (congrFun h k)
  simpa only [projected,e,own,Option.some.injEq] using eq

#print axioms projectInj
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
