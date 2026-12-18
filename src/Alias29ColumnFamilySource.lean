import Alias29ColumnFamilyAddresses
import Alias29ColumnFamilyLayout
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

variable {D : Finset Query} {A : Type} {l : Nat} {g : Layout A l}

def OpenSpace (D : Finset Query) := ∀ l ≤ 3, ∀ q, region l q → q ∈ D
def Agrees (l : Nat) (x y : D → Ans) :=
  ∀ d : D, ¬region l d.val → qLow d.val ≠ 2 → x d = y d

structure Source (D : Finset Query) {A : Type} {l : Nat} (g : Layout A l) where
  tips : A → (D → Ans) → Leaves
  tests : ∀ a : A, (D → Ans) → Check (g.profile a)
  keep : ∀ a x y, Agrees l x y → tips a x = tips a y
  hold : ∀ a x y, Agrees l x y → tests a x = tests a y

namespace Source
variable (s : Source D g) (cap : OpenSpace D)
def draw (a : A) (x : D → Ans) : Block (g.profile a) ↪ D where
  toFun j := ⟨addr l (g.pos a) (g.profile a) (s.tips a x) j,
    cap l g.level _ (mem g.level (g.limit a) (g.hi a) (g.nt a) (g.he a) _ j)⟩
  inj' := fun _ _ e => inj g.level (g.limit a) (g.hi a) (g.nt a) (g.he a) (s.tips a x)
    (congrArg Subtype.val e)
theorem constant (a : A) (x y : D → Ans) (e : Agrees l x y) : s.draw cap a x = s.draw cap a y := by
  apply Function.Embedding.ext
  intro j
  apply Subtype.ext
  exact congrArg (fun v => addr l (g.pos a) (g.profile a) v j) (s.keep a x y e)
theorem within (a : A) (x : D → Ans) (j : Block (g.profile a)) :
    region l (s.draw cap a x j).val :=
  mem g.level (g.limit a) (g.hi a) (g.nt a) (g.he a) (s.tips a x) j
def place (a : A) : Placement D (Block (g.profile a)) where
  pick := s.draw cap a
  fixed x y h := by
    apply s.constant cap a
    intro d hd _
    exact h d (fun j e => hd (e ▸ s.within cap a x j))
theorem installOK (a : A) (x : D → Ans) (v : Block (g.profile a) → Ans) :
    Agrees l ((s.place cap a).install x v) x := by
  intro d hd _
  apply dif_neg
  rintro ⟨j,e⟩
  subst d
  exact hd (s.within cap a x j)
def build : Layer D A l where
  profile := g.profile
  small := g.hi
  nt := g.nt
  atLayer := g.he
  tape := s.place cap
  checks := s.tests
  stable a b x v := s.hold b _ _ (s.installOK cap a x v)
  held a b x v := s.constant cap b _ _ (s.installOK cap a x v)
  separate a b ne x i j e := ne (g.unique (eq_pos g.level (g.limit a) (g.limit b)
    (g.hi a) (g.nt a) (g.he a) (g.hi b) (g.nt b) (g.he b)
    (s.tips a x) (s.tips b x) i j (congrArg Subtype.val e)).symm)
#print axioms build
end Source
end
end Alias29.Shortage.Keys.Family
