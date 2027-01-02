import HeavyMarkerActual2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

theorem base :
    (firstFrame k r j).atSite 0 ((Event.path k r).site (j+1)) 1 := by
  rw [Path.follows]
  cases h : (Event.path k r).dir j <;>
    simp [firstFrame,Sibling,FrameOf.atSite,orient,Geometry.size,Geometry.same,step,h] <;> omega

variable (hj : j < 36)

def zeroPrefix (m : ℕ) := zeros (take j hj (Reentry.draw k r).1.2) m = true

theorem zero_bit {m : ℕ} (hm : m < 6) (h : zeroPrefix k r j hj (m+1)) :
    (firstFrame k r j).turnBit false = (Event.path k r).dir (j+1+m) := by
  have hz := (zeros_iff _ _).mp h m (by omega)
  unfold turnAt at hz
  have he : (⟨m%6,by omega⟩ : Fin 6) = ⟨m,hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
  rw [he,physical_bit] at hz
  change (firstFrame k r j).turnBit false = Event.turn r (j+1+m)
  rw [show j+1+m = j+m+1 by omega]
  cases e : (firstFrame k r j).reverse <;> cases b : Event.turn r (j+m+1) <;>
    simp [FrameOf.turnBit,e,b] at hz ⊢

theorem at_size {m : ℕ} (hm : m ≤ 6) (h : zeroPrefix k r j hj m) :
    (firstFrame k r j).atSite m ((Event.path k r).site (j+1+m)) (Geometry.size m) := by
  induction m with
  | zero => simpa [Geometry.size] using base k r j
  | succ m ih =>
    have hp : zeroPrefix k r j hj m := by
      unfold zeroPrefix at h ⊢
      rw [zeros,Bool.and_eq_true] at h
      exact h.1
    have hs := (firstFrame k r j).stepSite (ih (by omega) hp) false
    rw [zero_bit k r j hj (by omega : m < 6) h] at hs
    rw [Nat.add_succ, Path.follows,size_succ]
    simpa using hs
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.base
#print axioms MarkerTerms.NearArc.zero_bit
#print axioms MarkerTerms.NearArc.at_size
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
