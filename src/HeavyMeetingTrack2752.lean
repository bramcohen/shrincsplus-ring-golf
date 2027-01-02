import HeavyMeetingEntry2752
import HeavyReadProduct2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {R L : Type} [Fintype L] (b : Read.Word) (x : L → Draw R)

def tracks (y : L → Draw R) := ∀ i, (x i).1 = (y i).1 ∧ (x i).2.1 = (y i).2.1 ∧
  agrees (x i).1 b (x i).2.2 (y i).2.2

def pads := family (fun i => (x i).1) (fun _ => b) (fun i => (x i).2.2)

def replaceBits (p : L → Read.Word) : L → Draw R :=
  fun i => ((x i).1,(x i).2.1,p i)

theorem replace_inj : Function.Injective (replaceBits x) :=
  fun _ _ e => funext fun i => congrArg (fun y : L → Draw R => (y i).2.2) e

theorem pads_iff (p : L → Read.Word) :
    p ∈ pads b x ↔ ∀ i, agrees (x i).1 b (x i).2.2 (p i) := by
  simp only [pads,family,Fintype.mem_piFinset,compatible]

theorem fibre (S : Finset (L → Draw R)) (ok : ∀ p ∈ pads b x, replaceBits x p ∈ S) :
    S.filter (tracks b x) = (pads b x).image (replaceBits x) := by
  ext y
  rw [mem_filter,mem_image]
  constructor
  · intro h
    refine ⟨fun i => (y i).2.2,(pads_iff b x _).mpr (fun i => (h.2 i).2.2),?_⟩
    exact funext fun i => Prod.ext (h.2 i).1 (Prod.ext (h.2 i).2.1 rfl)
  rintro ⟨p,hp,rfl⟩
  exact ⟨ok p hp,fun i => ⟨rfl,rfl,(pads_iff b x p).mp hp i⟩⟩

#print axioms replace_inj
#print axioms pads_iff
#print axioms fibre
end Meeting
end
end Uniform2752.Heavy.Middle
