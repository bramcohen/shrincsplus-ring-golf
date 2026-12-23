import Alias29CoverBits

/-! Executable tile geometry shared by the coverage proofs and the late-count checker. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

abbrev Tile := Nat × Int
def tile (h : Nat) (r : Int) (i : Nat) : Tile :=
  let d := size (h-i-1)
  (i,(r+d)/(2*d))

def legal (h : Nat) (l r : Int) (i : Nat) : Prop :=
  let x := (tile h r i).2
  l < L h i x ∧ L h i x ≤ r ∧ r < R h i x
instance (h : Nat) (l r : Int) (i : Nat) : Decidable (legal h l r i) := by unfold legal;dsimp;infer_instance

end Short2755.Primary.RootGame.Alias29.Reentry.Cover
