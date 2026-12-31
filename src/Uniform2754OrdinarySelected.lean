import Uniform2754OrdinaryReplayAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
variable {H X : Type} [DecidableEq H]
def record (s : H → ℕ) (U : Finset H) (h : ℕ) := fun j => if j ∈ U then h else s j
def priceTree (rule : ℕ → ℕ → Move) (B : Finset H → (H → ℕ) → ℚ) :
    ℕ → ℕ → Finset H → ℕ → Finset H → (H → ℕ) → ℚ
 | 0,_,_,_,V,s => B V s
 | n+1,h,S,k,V,s =>
   if k=0 then B V s else
   match rule h k with
   | .stop => B V s
   | .draw =>
     ∑ i ∈ S, ∑ j ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),
       ((min j k : ℕ):ℚ)/k * priceTree rule B n h (S.erase i) (k-j) (insert i V)
        (record s {i} j)
   | .split c =>
     if k ≤ c*h then
      ∑ U ∈ S.powerset.filter (fun U => U.card ≤ c),
        if k ≤ U.card*h then B (V ∪ U) (record s U h)
        else priceTree rule B n (lower h) (S \ U) (k-U.card*h) (V ∪ U) (record s U h)
     else B V s
variable {A : X → H → ℕ → Prop} {D S V U : Finset H} {W P R : Finset X} {s : H → ℕ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
