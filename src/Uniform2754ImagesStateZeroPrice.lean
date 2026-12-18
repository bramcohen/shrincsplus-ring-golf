import Uniform2754ImagesStateCharge
import Uniform2754ImagesStateOwner
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
variable {V W : Type} {n m : ℕ}
theorem scanAll (l u : Fin n → V) (i : ℕ) :
    scan (fun _ _ => true) ((List.finRange n).map l) ((List.finRange n).map u)
        (n+n) 0 i = extensions n i := by
  have g := scan_eq (fun _ _ => true) ((List.finRange n).map l) ((List.finRange n).map u) i
  simp only [List.length_map,List.length_finRange] at g
  rw [g,extensions,show n+n = (List.finRange n).length + (List.finRange n).length by simp]
  simp only [scan_eq,tauH,List.length_map,discovered]

theorem zeroPrice (l u : Machine V) (a b : Fin n → V) (f : V × V → W)
    (order : Fin m ↪ (Fin n × Fin n))
    (le : m ≤ (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).length)
    (get : ∀ i, order i =
      (disc (fun _ _ => true) (List.finRange n) (List.finRange n) (2*n)).get (i.castLE le))
    {L U : ℕ → ℕ} {g : l.State → ℕ} {h : u.State → ℕ}
    (x : priced l ((List.finRange n).map a) g L) (y : priced u ((List.finRange n).map b) h U) :
    priced (mapFeed (fun _ _ => true) f n (weave l u))
      ((List.finRange m).map (fun i => f (a (order i).1,b (order i).2)))
      (pairedCost (fun _ _ => true) f n 8 l u g h)
      (fun i => let k := extensions n i
                8*k + L ((k+1)/2) + U (k/2)) := by
  have e := paired (fun _ _ => true) f n m 8 x y (by simp) (by simp)
  simp only [scanAll,discovered] at e
  rw [←two_mul,first_keys _ _ le,List.map_map] at e
  simp only [Function.comp_def,←get] at e
  exact e
#print axioms zeroPrice
end
end Uniform2754.Calls.Wire.Opening
