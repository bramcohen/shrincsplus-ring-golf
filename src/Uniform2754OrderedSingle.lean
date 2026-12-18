import Uniform2754OrderedRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
open Contacts Cover Finset Paired Paths History2754.Witness
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run}
  {m : Paired.Mask} {x : Row H 8}

def live8 (b : H → Run) := (univ.filter fun i => b i ≠ .dark).card

def rosterLimit (b : H → Run) : ℕ := min (Fintype.card H) (blockLimit (live8 b))

theorem enough8 (b : H → Run) : live8 b ≤ rosterLimit b :=
  le_min (card_le_univ _) (blockLimit_ok _)

theorem rosterCount (b : H → Run) (v j l n R : ℕ)
    (active : live8 b = v+j+l) (split : Fintype.card H = n+(v+R)+j+l) :
    live8 b = Fintype.card H - n - R := by omega

def single8 (q z : ℕ) (b : H → Run) (x : Row H 8) (rule : Rules) (fuel : ℕ) : Menu q z b x :=
  match e : firstLoss (deficient b 8 x) [0,1,2,3] with
  | some d =>
    if 2 ≤ d.val ∧ (∀ i, deficient b 8 x i → i = d) then
      firstPriced q z b x d e (rosterLimit b) (enough8 b) rule fuel
    else retain8 q z b x rule fuel [0,1,2,3]
  | none => retain8 q z b x rule fuel [0,1,2,3]

#print axioms single8
#print axioms rosterCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Draws
