import Uniform2754ChainOrderedProofNativeProviders
import Uniform2754ChainOrderedProofNativeDates40
import Uniform2754ChainOrderedProofNativeDates44
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



open Census.Packed

namespace Invoice
open Census (Group Tick)


variable {c : ℕ}

theorem certified (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4) : Cert p b := by
  have top := p.isLt
  have cases : p.val=32 ∨ p.val=33 ∨ p.val=34 ∨ p.val=35 ∨ p.val=36 ∨ p.val=37 ∨ p.val=38 ∨ p.val=39 ∨ p.val=40 ∨ p.val=41 ∨ p.val=42 ∨ p.val=43 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h
  · have ep : p = 32 := Fin.ext h
    have eb : b = 8 := Fin.ext (by change b.val = 8;omega)
    rw [ep,eb];exact cert33
  · have ep : p = 33 := Fin.ext h
    have eb : b = 8 := Fin.ext (by change b.val = 8;omega)
    rw [ep,eb];exact cert34
  · have ep : p = 34 := Fin.ext h
    have eb : b = 8 := Fin.ext (by change b.val = 8;omega)
    rw [ep,eb];exact cert35
  · have ep : p = 35 := Fin.ext h
    have eb : b = 8 := Fin.ext (by change b.val = 8;omega)
    rw [ep,eb];exact cert36
  · have ep : p = 36 := Fin.ext h
    have eb : b = 9 := Fin.ext (by change b.val = 9;omega)
    rw [ep,eb];exact cert37
  · have ep : p = 37 := Fin.ext h
    have eb : b = 9 := Fin.ext (by change b.val = 9;omega)
    rw [ep,eb];exact cert38
  · have ep : p = 38 := Fin.ext h
    have eb : b = 9 := Fin.ext (by change b.val = 9;omega)
    rw [ep,eb];exact cert39
  · have ep : p = 39 := Fin.ext h
    have eb : b = 9 := Fin.ext (by change b.val = 9;omega)
    rw [ep,eb];exact cert40
  · have ep : p = 40 := Fin.ext h
    have eb : b = 10 := Fin.ext (by change b.val = 10;omega)
    rw [ep,eb];exact cert41
  · have ep : p = 41 := Fin.ext h
    have eb : b = 10 := Fin.ext (by change b.val = 10;omega)
    rw [ep,eb];exact cert42
  · have ep : p = 42 := Fin.ext h
    have eb : b = 10 := Fin.ext (by change b.val = 10;omega)
    rw [ep,eb];exact cert43
  · have ep : p = 43 := Fin.ext h
    have eb : b = 10 := Fin.ext (by change b.val = 10;omega)
    rw [ep,eb];exact cert44
#print axioms certified
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
