import Uniform2754IncompleteD1MomentFields
import Uniform2754IncompleteD1PackedParts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

set_option exponentiation.threshold 4096

def anchoredCell {book : hasPrices} {i : Fin 28} {j : Fin 44} {k : Fin 3}
    (active : inRange j) (s : Schedule) (a r b : ℕ)
    (fields : MomentFields i j k (multiplier i k * 2^192) a)
    (terms : termRows (moments j k i) (i.val+1)
      (fun c => (atCell book s i j k).byCount (moments j k i) c * 2^252) i.val r)
    (area : (atCell book s i j k).areaTotal (moments j k i) * multiplier i k * 2^444 ≤ b)
    (fits : (_root_.Uniform2754.D1.Packed.loop i.val a r _root_.Uniform2754.D1.Packed.zero + b) *
      10^8 ≤ _root_.Uniform2754.D1.cells i j k * 2^444) :
    CellCheck book i j k :=
  ⟨s,a,r,b,packedParts _ _ _ _ _ _ _ (fields.bound active.2) terms,area,fits⟩

#print axioms anchoredCell
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
