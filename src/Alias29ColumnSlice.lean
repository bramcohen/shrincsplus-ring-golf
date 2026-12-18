import Alias29ColumnPad
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.External.Experiment
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

variable {b n : Nat} {l r : Shp} {D : Type}
abbrev Branch (l r : Shp) := (Address l ⊕ Inp Node l) ⊕ (Address r ⊕ Inp Node r)

namespace Slice
def upper (l r : Shp) : Inp Node l ↪ Branch l r :=
  ⟨fun j => .inl (.inr j),fun _ _ e => Sum.inr.inj (Sum.inl.inj e)⟩

variable (p : Placement D (Branch l r)) (h : Spacious l)
def low (x : D → Ans) := assign l (fun i => x (p.pick x (.inl (.inl i))))
def read (x : D → Ans) := fun i => x (p.pick x (upper l r i))
def right (x : D → Ans) :=
  (assign r (fun i => x (p.pick x (.inr (.inl i)))),fun i => x (p.pick x (.inr (.inr i))))

def Same (x y : D → Ans) := ∀ d, (∀ i, p.pick x (upper l r i) ≠ d) → y d = x d

theorem fix {x y : D → Ans} (e : Same p x y) : p.pick y = p.pick x := by
  apply p.fixed
  intro d nd
  exact e d fun i => nd _

theorem low_eq {x y : D → Ans} (e : Same p x y) : low p y = low p x := by
  unfold low
  rw [fix p e]
  apply congrArg
  funext j
  apply e
  intro i eq
  cases (p.pick x).injective eq

theorem right_eq {x y : D → Ans} (e : Same p x y) : right p y = right p x := by
  unfold right
  rw [fix p e]
  apply Prod.ext
  · apply congrArg (assign r)
    funext j
    apply e
    intro i eq
    cases (p.pick x).injective eq
  · funext j
    apply e
    intro i eq
    cases (p.pick x).injective eq

def left (p : Placement D (Branch l r)) (h : Spacious l) : Placement D Sites where
  pick x := ((slots h (low p x)).pick.trans (upper l r)).trans (p.pick x)
  fixed x y hg := by
    have e : Same p x y := fun d nd => hg d fun j => nd _
    rw [fix p e, low_eq p e]

theorem same [DecidableEq D] (x : D → Ans) (z : Sites → Ans) :
    Same p x ((left p h).install x z) := by
  intro d hd
  apply dif_neg
  rintro ⟨j,e⟩
  exact hd _ e

theorem reads [DecidableEq D] (x : D → Ans) (z : Sites → Ans)
    (i : Inp Node l) (hi : i ∈ exl merkleNodeOf rsd l (low p x)) :
    read p ((left p h).install x z) i = z ((slots h (low p x)).index i) := by
  have e := same p h x z
  unfold read
  rw [fix p e]
  have a := (left p h).fresh x z ((slots h (low p x)).index i)
  change (left p h).install x z (p.pick x (upper l r ((slots h (low p x)).pick _))) = _ at a
  rw [(slots h (low p x)).back _ hi] at a
  exact a
#print axioms left
#print axioms reads
end Slice
end
end Alias29.Shortage
