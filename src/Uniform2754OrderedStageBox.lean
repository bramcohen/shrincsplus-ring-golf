import Uniform2754OrderedMarkedSlice
import Uniform2754ChainOrderedProofNative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Paired.Forest Finset
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {k : Fin 3} {A T : Finset (Core k)} {d i j lag m : ℕ} {w : Path} {M : ℚ}

open _root_.Uniform2754.OrderedAssign.Placement
variable {n : ℕ} {S : Fin n → Finset (Core k)} {Y : Fin n → ℚ}
    {s : Fin n → Status} {off : Fin n → ℤ} {inner : Fin n} {g : List Cover.Tile}

def stageBox (packet : LivePacket k S w i Y s off inner)
    (hw : (w.site 0).val < Event.width k)
    (lo : 27 ≤ i+1) (hi : i+1 ≤ 32) (hl : lag ≤ 3)
    (short : g.length ≤ 10) (legal : ∀ b, (g.get b).1+2 ≤ g.length)
    (owner : Fin g.length ↪ Fin n)
    (a : _root_.Uniform2754.OrderedAssign.Placement.Plan g.length)
    (U : Fin g.length → Finset (Core k)) (sub : ∀ b, U b ⊆ S (owner b))
    (pins : Fin g.length → Pin)
    (marks : ∀ b, ∀ v ∈ U b, markAt (routeOf k v) w i (g.get b).1 (g.get b).2)
    (hits : ∀ b, ∀ v ∈ U b, firstVisit (routeOf k v) w i lag g b (a b) (pins b))
    (weight : ℚ) (nn : 0 ≤ weight) :
    _root_.Uniform2754.OrderedAssign.Placement.Box (routeOf k) w i lag g a where
  U := U
  c := fun b => Y (owner b) * sliceFee (i+1) lag g.length (s (owner b))
  pins := pins
  old := fun b => markedSlice hw (packet.stage _) (sub b) lo (by have := legal b;omega)
    (legal b) short hl (marks b)
  marks := marks
  hits := hits
  weight := weight
  nn := nn
#print axioms stageBox
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
