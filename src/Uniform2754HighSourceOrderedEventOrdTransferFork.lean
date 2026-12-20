import Uniform2754HighSourceOrderedEventOrdPinSingle

/-! Expand a requested parent into its two child choices. A hidden
copy has a nonempty label and must service at least one child. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
open ForestJoint ForestMass PinFlow
set_option maxRecDepth 6000

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
local notation "L" => labels R b P E 46

/-- A nonempty child edge is either hidden or receives its own
mark along the canonical leg. -/
def request (t : ℕ) (x c : Site) : PinFlow Pin :=
  let f := branch R P E L (t+1) c
  if c ∈ R (t+1) then 0 else
  PinFlow.C (E t c) *
    ((if (t+1,c) ∈ P then 0 else PinFlow.through (t+1,c) f) +
     (if canonLeg (R t) P t x c then
        PinFlow.C (PinFlow.marked b P (t+1) c) * (PinFlow.X (t+1,c) * f) else 0))

theorem arc_request (t : ℕ) (ht : t ≤ 44) (x c : Site) :
    arc R b P E (46-(t+1)) t x c = 1 + request R b P E t x c := by
  have h : 46-(t+1) = 46-(t+1+1)+1 := by omega
  rw [h,arc,leg_succ]
  change PinFlow.incoming R b P E t x c (branch R P E L (t+1) c) = _
  unfold PinFlow.incoming request
  by_cases hc : c ∈ R (t+1) <;> simp only [hc, if_true, if_false, add_zero]

local notation "D" => (fun t x j => request R b P E t x (step x j))

theorem fork_request (t : ℕ) (ht : t ≤ 44) (x : Site) :
    branch R P E L t x = (1 + D t x false) * (1 + D t x true) := by
  change arc R b P E (46-(t+1)) t x (step x false) *
    arc R b P E (46-(t+1)) t x (step x true) = _
  rw [arc_request R b P E t ht,arc_request R b P E t ht]

theorem nonempty_request (t : ℕ) (ht : t ≤ 44) (x : Site) :
    PinFlow.through (t,x) (branch R P E L t x) =
      D t x false + D t x true + D t x false * D t x true := by
  have ha : Avoids (t,x) (branch R P E L t x) := by
    change Avoids (t,x) (arc R b P E (46-(t+1)) t x (step x false) *
      arc R b P E (46-(t+1)) t x (step x true))
    exact (avoids_past le_rfl).mul (avoids_past le_rfl)
  have hs : PinFlow.through (t,x) (branch R P E L t x) = branch R P E L t x - 1 := by
    apply PinFlow.ext
    funext A
    rw [sub_coeff,one_coeff]
    by_cases he : A = ∅
    · subst A
      simp [PinFlow.through,branch_unit]
    by_cases hm : (t,x) ∈ A
    · simp only [PinFlow.through,hm,or_true,if_true,ha _ hm,he,if_false,sub_zero]
    · simp [PinFlow.through,he,hm]
  rw [hs,fork_request R b P E t ht]
  ring

#print axioms nonempty_request
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
