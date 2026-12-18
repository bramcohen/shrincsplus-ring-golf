import Uniform2754OrderedFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run}
  {m : Paired.Mask} {x : Row H 8}

def blockLimit (n : ℕ) := if n ≤ 5 then 5 else if n ≤ 10 then 10 else n

theorem blockLimit_ok (n : ℕ) : n ≤ blockLimit n := by
  unfold blockLimit
  split_ifs <;> omega

def priced8 (q z : ℕ) (b : H → Run) (x : Row H 8) (rule : Rules) (n : ℕ) :
    Menu q z b x :=
  match e : firstLoss (deficient b 8 x) [0,1,2,3] with
  | none => grant q z b x
  | some d =>
      let prior := (univ.filter fun i => b i ≠ .dark).card
      mergeMenus (firstPriced q z b x d e (blockLimit prior) (blockLimit_ok prior) rule n)
        (retain8 q z b x rule n ([0,1,2,3].erase d))

#print axioms priced8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
