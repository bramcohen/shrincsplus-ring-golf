import Uniform2754IncompleteTerminalAttach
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
namespace Terminal
variable {V s : Finset (Fin n)}

theorem meanGuard (s : Finset (Fin n)) (F : EndRow s → ℚ) :
    avg (fun d => F (guardColumn s d)) = avg F := by
  have h := joint s (fun _ _ z => F z)
  simp only [avgConst] at h
  exact h

theorem meanPull (sub : V ⊆ s) (F : GuardTile.Digit × (V → GuardTile.Digit) → ℚ) :
    avg (fun z => F (pullGuard sub z)) = avg F := by
  rw [←meanGuard s (fun z => F (pullGuard sub z)),avgProd F]
  exact GuardTile.restrictJoint V (fun u v => F (u,v))

theorem allMass (sub : V ⊆ s) (e : Shape n) :
    probability (fun z => allBranches V e (pullGuard sub z)) =
      probability (allBranches V e) :=
  meanPull sub (fun z => Masks.ind (allBranches V e z))

#print axioms allMass
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
