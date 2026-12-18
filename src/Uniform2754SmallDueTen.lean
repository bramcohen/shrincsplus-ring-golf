import Uniform2754SmallDueData
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
abbrev Code := ℕ × ℕ × ℕ × ℕ

def ten : List Code :=
  [(1,0,1,0),(1,0,2,0),(1,0,4,0),(1,0,8,0),
   (2,0,2,0),(4,0,4,0),(8,0,8,0),
   (2,1,2,1),(4,1,4,1),(8,0,8,1)]

def pay8 : Status → ℕ
  | .pending => 1
  | .centered => 4096
  | .released a _ rad mark => Paired.enter (8-a) (if 8-a=2 then 2 else 0) (premium rad mark)

def early8 (s : Status) := match Early.gateAt s with
  | .released 6 _ _ _ => 1
  | _ => (0:ℕ)
def code (d : Fin 4) (s : Status) : Code :=
  (pay8 s,early8 s,unitsAt d s,ageAt s)

theorem fee_eq (u : ℕ) (s : Status) :
    4096 * s.rate u 8 (Cohorts.high 8 s) = (pay8 s:ℚ) := by
  cases s with
  | centered => norm_num [Status.rate,pay8]
  | pending => norm_num [Status.rate,startRate,Reentry.num,Reentry.den,pay8]
  | released a i rad mark =>
    simp only [Status.rate,pay8,Cohorts.high]
    ring

set_option maxHeartbeats 12000000 in
private theorem classifyFinite :
    ∀ d : Fin 4, ∀ a : Fin 7, ∀ i : Fin 4, ∀ rad : Fin 5, ∀ m : Bool,
      (rad.val=1 ∨ rad.val=2 ∨ rad.val=4) →
      code d (.released a.val i.val rad.val m) ∈ ten := by decide +kernel

theorem classified {s : Status} (h : Paired.History2754Arrival.regular 7 s) (off : s.live=false) :
    code d s ∈ ten := by
  cases s with
  | centered => contradiction
  | pending => exact List.Mem.head _
  | released a i rad mark =>
    obtain ⟨ha,hi,hr,_⟩ := h
    exact classifyFinite d ⟨a,ha⟩ ⟨i,hi⟩ ⟨rad,by rcases hr with e|e|e <;> omega⟩ mark hr
#print axioms classified
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
