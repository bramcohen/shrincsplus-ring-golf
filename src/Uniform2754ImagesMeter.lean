import Uniform2754ImagesTotalDemand
namespace Uniform2754.Calls.Wire.Opening
open Finset BigOperators
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable (w : Width)
def limited (n : ℕ) : Trace (search w) :=
  let f := full _ (search_unique w)
  ⟨f.calls.take n,fun y hy => f.valid y (List.mem_of_mem_take hy),f.once.take⟩
theorem limitedLen (n : ℕ) : (limited w n).calls.length = min n (cost (search w)) := by
  simp only [limited,List.length_take,full_len]

variable (p : Place) (x : Bases) (r : Request) (t : Table)
theorem countFits : (physicalOutcome w p x r t).1 ≤ 722181 := by
  obtain ⟨a,b⟩ := walk_le r.good r.anyOffer (readUpper p t .offer) (directOffers w p x t) 14
  exact a.trans (b.trans (by unfold directOffers combine;rw [List.length_take];exact min_le_left _ _))

def meter : Visit w where
  base := full _ (fixed_unique w)
  below := limited w (rootDemand w p x t (physicalOutcome w p x r t).1)
  offers := indices _ (countFits w p x r t)
  distinct := indices_once _ _
  replay := if (physicalOutcome w p x r t).2 then none else
    (indices _ (countFits w p x r t)).getLast?
  accepted := by intro i u;split at u <;> simp_all

theorem measured : (meter w p x r t).work =
    min (used w p x r t) (cost (search w) + (physicalOutcome w p x r t).1) := by
  simp only [Visit.work,meter,limitedLen,indices_len,used]
  omega
#print axioms measured
end
end Uniform2754.Calls.Wire.Opening
