import Uniform2754IncompleteWaveReturnOnly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {B j d : ℕ} {bs : List Bool} {inner : Bool}

def TrueBand (k : Fin 3) (B : ℕ) (bs : List Bool) (j : ℕ) (inner : Bool)
    (d : ℕ) (a : Role) :=
  ∃ z ∈ grid inner d, let s := gridSite inner d z
                     MarkSnap k B (j+1-B+s.1) bs j s.1 s.2 false a

theorem trueBandMass (lo : B ≤ j) (hi : j+1+d < 46) :
    MassBound (TrueBand k B bs j inner d) (1 + 2^(d-1-inner.toNat)) := by
  let F := fun z : ℤ => MarkSnap k B (j+1-B+(gridSite inner d z).1)
    bs j (gridSite inner d z).1 (gridSite inner d z).2 false
  have eq : (∑ _z ∈ grid inner d, (1:ℚ)) = 1 + 2^(d-1-inner.toNat) := by
    rw [sum_const,nsmul_eq_mul,mul_one,gridSize]
    norm_cast
  rw [←eq]
  apply massCases (grid inner d) (fun _ => 1) F (fun _ h => h)
  intro z _
  have le : (gridSite inner d z).1 ≤ d := by
    unfold gridSite
    split <;> simp
  exact markMass (k:=k) (bs:=bs) (y:=(gridSite inner d z).2)
    (d:=(gridSite inner d z).1) (l:=j+1-B+(gridSite inner d z).1) lo
    (by omega) (by omega) false

#print axioms trueBandMass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
