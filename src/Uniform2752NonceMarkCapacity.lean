import Uniform2752NonceSixBill
import Uniform2752ReaderBalance

/-! NonceMarkCapacity2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace MarkCapacity

variable {I L : Type} (row : L → Fin 14) (E : I → L → Answer → Prop)

def Admissible (T : L → Answer → Prop) : Prop :=
  ∀ k, FitsRow (row k) (T k)

def Covers (T : L → Answer → Prop) : Prop :=
  ∀ i, ∃ k w, E i k w ∧ T k w

def selected (f : I → L × Answer) (k : L) (w : Answer) : Prop :=
  ∃ i, f i = (k,w)

def Allocation : Prop :=
  ∃ f : I → L × Answer, (∀ i, E i (f i).1 (f i).2) ∧
    ∀ k, ((univ.filter (selected f k)).card : ℚ) ≤ 2^256 * physicalCap (row k)

theorem allocation_iff :
    Allocation row E ↔ ∃ T, Admissible row T ∧ Covers E T := by
  constructor
  · rintro ⟨f,h,b⟩
    exact ⟨selected f,b,fun i => ⟨(f i).1,(f i).2,h i,i,rfl⟩⟩
  · rintro ⟨T,fit,cov⟩
    have exists_pair (i : I) : ∃ z : L × Answer, E i z.1 z.2 ∧ T z.1 z.2 := by
      obtain ⟨k,w,e,t⟩ := cov i
      exact ⟨(k,w),e,t⟩
    let f := fun i => Classical.choose (exists_pair i)
    have both (i : I) : E i (f i).1 (f i).2 ∧ T (f i).1 (f i).2 :=
      Classical.choose_spec (exists_pair i)
    refine ⟨f,fun i => (both i).1,?_⟩
    intro k
    apply (fit k).subset (q := selected f k)
    rintro w ⟨i,h⟩
    have t := (both i).2
    rw [h] at t
    exact t

#print axioms allocation_iff
end MarkCapacity
end
end Uniform2754.Compiler.Tape.ReaderService
