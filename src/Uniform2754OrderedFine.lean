import Uniform2754OrderedSingle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run}
  {m : Paired.Mask} {x : Row H 8}


def fineLimit (b : H → Run) : ℕ :=
  if live8 b ≤ 5 then live8 b else rosterLimit b

theorem fine_enough (b : H → Run) : live8 b ≤ fineLimit b := by
  unfold fineLimit
  split
  · exact le_rfl
  · exact enough8 b

theorem fine_count (b : H → Run) (v j l n R : ℕ)
    (active : live8 b = v+j+l) (split : Fintype.card H = n+(v+R)+j+l) :
    let c := Fintype.card H - n - R
    fineLimit b = if c ≤ 5 then c else min (Fintype.card H) (blockLimit c) := by
  unfold fineLimit rosterLimit
  rw [rosterCount b v j l n R active split]

def fine8 (q z : ℕ) (b : H → Run) (x : Row H 8) (rule : Rules) (fuel : ℕ) : Menu q z b x :=
  match e : firstLoss (deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, deficient b 8 x i → i = d) then
      firstPriced q z b x d e (fineLimit b) (fine_enough b) rule fuel
    else retain8 q z b x rule fuel [0,1,2,3]
  | none => retain8 q z b x rule fuel [0,1,2,3]

#print axioms fine8
#print axioms fine_count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
