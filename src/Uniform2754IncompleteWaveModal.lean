import Uniform2754IncompleteWaveClear
import Uniform2754IncompleteWaveBroken
import Uniform2754IncompleteTerminalNormalize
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)
variable {k : Fin 3} {B M : ℕ} {m : MaskRow (univ : Finset (Fin n))} {r : Ticket} {b : Bucket n} {x : Fin n → Choice} {good : Bool}

theorem actualWordDraw (small : n ≤ 28) (branch : B = 28 ∨ B = 32)
    (regular : Event.regular k b r)
    (u : WordWitness B k r b univ B m x M)
    (flag : good = true → clearSlots (Terminal.added univ x false) x M)
    (pen : ℚ≥0) (K : Finset (Fin n) → ℚ≥0)
    (next : ∀ X ⊆ (Terminal.active univ x)ᶜ,
      earlier (Event.tapes k b) (Event.path k r) B (slotsOf M) X → 1 ≤ K X) :
    1 ≤ (repairs capacity28 B 28 pen good M (Terminal.active univ x).card).draw
      (siteTest (Event.tapes k b) (Event.path k r) B) (Terminal.active univ x)ᶜ K := by
  have live : activeSet k (Event.path k r) b B (Terminal.active univ x) :=
    fun a ha => ((activeIff u.models a).mp ha).2
  exact wordDraw small branch u.bound live (brokenOfMiss regular u.fail)
    (fun h => silentOfClear u.models u.bound (flag h)) pen K next

#print axioms actualWordDraw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
