import Uniform2754ImagesStateServeTrack
import Uniform2754ImagesStateTreeTrack
import Uniform2754ImagesStateReceipt
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (r : Request) (a : Table)

theorem billObserved :
    bill w p x r a = (streamed w p x r a).map (fun y =>
      (y.1,workFrom w p x a y.2.position)) := by
  obtain ⟨I,b,h⟩ := treeTracked w p x a (levels w) 0
  obtain ⟨J,c,g⟩ := treeTracked w p x a (levels w) 1
  have start : (interleaveTrack I J).atIndex (rootMachine w p x a).start 0 := ⟨rfl,b,c⟩
  dsimp only [bill,streamed,runMachine]
  cases q : serving (eqr (rsd 7)) (rootMachine w p x a).next r.good r.anyOffer
      (readUpper p a .offer) 722181 14 (startCursor (capAt w (levels w))) (rootMachine w p x a).start with
  | none => rfl
  | some y =>
    obtain ⟨v,d,z⟩ := y
    obtain ⟨⟨_,l,f⟩,_,pos⟩ := servingTrack (eqr (rsd 7)) (rootMachine w p x a).next
      r.good r.anyOffer (readUpper p a .offer) (interleaveTrack I J)
      722181 14 (startCursor (capAt w (levels w))) (rootMachine w p x a).start
      v d z start (Nat.zero_add _).le q
    simp only [startCursor] at pos
    have left := h _ _ l (by omega)
    have right := g _ _ f (by omega)
    change some (v,d.position + treeSpend w p x a (levels w) 0 z.2.1 +
      treeSpend w p x a (levels w) 1 z.2.2) = some (v,workFrom w p x a d.position)
    rw [left,right]
    rfl

theorem tally_eq : tally w p x r a = stateVisit w p x r a := by
  rw [tally,billObserved,stateVisit]
  cases streamed w p x r a with
  | none => rfl
  | some y =>
    obtain ⟨v,d⟩ := y
    by_cases h : v.1 ≤ 722181
    · simp only [Option.map_some,dif_pos h];rfl
    · simp only [Option.map_some,dif_neg h]
#print axioms billObserved
#print axioms tally_eq
end
end Uniform2754.Calls.Wire.Opening
