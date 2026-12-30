import HeavyMeetingWeight2752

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

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)
variable (f : Option (Fin 4)) (F : Finset (Fin q))
variable (h : Forced k a r z f F)
  (u : Fin (number k a r z.val) ≃ ↥(initial k a r z))
  (v : Fin (arrived k a r z - compulsory f) ≃ ↥(incoming k a r z \ F))
  (w : Fin (compulsory f) ≃ ↥F)

abbrev Slots := Positions (number k a r z.val) (arrived k a r z) f
abbrev Ranked := Fin (radix z.val)
def targetBits := bits (Event.turn r) (4*z.val)

def accepted (t : WordTariff.Data) :=
  (feasible (R:=Ranked z)
    (starts (WordTariff.inputs t k z) (number k a r z.val) (arrived k a r z) f)
    (targetBits r z) (number k a r (z.val+1))).filter
      fun y => common (strict z) (blockRank z r) (targetBits r z) y = actual k a r z

def observed (proof : Forced k a r z f F) : Slots k a r z f → Draw (Ranked z) :=
  draw k a r z ∘ ordering k a r z f F u v w proof

theorem tracked_mass (t : WordTariff.Data) (P : Words.Mask → ℚ) :
    (∑ y ∈ (accepted k a r z f t).filter (tracks (targetBits r z) (observed k a r z f F u v w h)),
      share (targetBits r z) y * P (common (strict z) (blockRank z r) (targetBits r z) y)) =
      P (actual k a r z) := by
  let b := targetBits r z
  let x := observed k a r z f F u v w h
  let S := accepted k a r z f t
  have ok : ∀ p ∈ pads b x, replaceBits x p ∈ S :=
    fun p hp => completed_mem k a r z f F h u v w t p ((pads_iff b x p).mp hp)
  calc
    _ = ∑ y ∈ S.filter (tracks b x), share b y * P (actual k a r z) := by
      refine sum_congr rfl fun y hy => ?_
      have eq : common (strict z) (blockRank z r) b y = actual k a r z :=
        (mem_filter.mp (mem_filter.mp hy).1).2
      exact congrArg (fun m => share b y * P m) eq
    _ = _ := by rw [← sum_mul,share_sum b x S ok,one_mul]

#print axioms tracked_mass
end Meeting
end
end Uniform2752.Heavy.Middle
