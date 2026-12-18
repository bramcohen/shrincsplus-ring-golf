import Uniform2754ImagesStateRoot
import Uniform2754ImagesStateTreePrice
import Uniform2754ImagesOnlineLimits
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node rsd)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
theorem rootMeter (p : Place) (r : Request) (a : Table) (cap : ℕ)
    {l u : Machine Node} {xs ys : List Node} {L U : ℕ → ℕ}
    {g : l.State → ℕ} {j : u.State → ℕ}
    (x : priced l xs g L) (y : priced u ys j U) (hl : xs.length = cap) (hu : ys.length = cap)
    (v : ℕ × Bool) (m : Cursor Node) (ok : online p r a cap (pull xs ys) = some (v,m)) :
    ∃ z : ℕ × l.State × u.State, serving (eqr (rsd 7)) (weave l u).next r.good r.anyOffer
      (readUpper p a .offer) 722181 14 (startCursor cap) (weave l u).start = some (v,m,z) ∧
      m.position + g z.2.1 + j z.2.2 = m.position + L ((m.position+1)/2) + U (m.position/2) := by
  obtain ⟨A,ha,hx⟩ := x
  obtain ⟨B,hb,hy⟩ := y
  have start : (Stream.both A B).atIndex (weave l u).start 0 := ⟨rfl,ha,hb⟩
  obtain ⟨z,q,_,a',b'⟩ := serving_ok (eqr (rsd 7)) (weave l u).next r.good r.anyOffer
    (readUpper p a .offer) _ (Stream.both A B) 722181 14 (startCursor cap) (weave l u).start v m start ok
  have bounds := (serveLimits (eqr (rsd 7)) (pull xs ys) r.good r.anyOffer
    (readUpper p a .offer) 722181 14 (startCursor cap) v m ok).2
  simp only [startCursor] at bounds
  exact ⟨z,q,by rw [hx _ _ a' (by omega),hy _ _ b' (by omega)]⟩
#print axioms rootMeter
end
end Uniform2754.Calls.Wire.Opening
