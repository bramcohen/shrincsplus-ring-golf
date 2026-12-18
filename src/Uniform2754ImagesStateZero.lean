import Uniform2754ImagesStatePairs
import Uniform2754CallsDiscover
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open _root_.Uniform2754.Calls.Stream
variable {V W : Type} {n m : ℕ}
theorem zeroPairs (l u : Machine V) (a b : Fin n → V) (f : V × V → W)
    (order : Fin m ↪ (Fin n × Fin n))
    (le : m ≤ (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).length)
    (get : ∀ i, order i =
      (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).get (i.castLE le))
    (x : realizes l ((List.finRange n).map a)) (y : realizes u ((List.finRange n).map b)) :
    realizes (mapFeed (fun _ _ => true) f n (weave l u))
      ((List.finRange m).map (fun i => f (a (order i).1,b (order i).2))) := by
  have e := pairMachine (fun _ _ => true) l u n m f _ _ (by simp) (by simp) x y
  rw [discovered,←two_mul,first_keys _ _ le,List.map_map] at e
  simp only [Function.comp_def,←get] at e
  exact e
#print axioms zeroPairs
end Uniform2754.Calls.Wire.Opening
