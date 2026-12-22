import Uniform2754LateWeightedTargets

/-! A binary search tree for repeated sums of products. Only exact list
matches are used. The branching key affects performance alone. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def key (l : List Nat) := l.foldl (fun a i => 16*a+i) 1

inductive Tree
  | leaf (ms : List Nat) (value : Nat)
  | fork (cut : Nat) (left right : Tree)

namespace Tree

def check (test : List Nat → Nat → Bool) : Tree → Bool
  | leaf ms v => test ms v
  | fork _ l r => check test l && check test r

def find (k : Nat) (ms : List Nat) : Tree → Option Nat
  | leaf xs v => if ms == xs then some v else none
  | fork cut l r => if k < cut then find k ms l else find k ms r

theorem sound {test : List Nat → Nat → Bool} {tree : Tree}
    (ok : tree.check test) (k : Nat) (ms : List Nat) (v : Nat)
    (hit : tree.find k ms = some v) : test ms v := by
  induction tree with
  | leaf xs a =>
    rw [find] at hit
    split at hit
    next eq =>
      have := eq_of_beq eq
      obtain rfl := Option.some.inj hit
      subst xs
      exact ok
    · contradiction
  | fork cut l r il ir =>
    rw [check,Bool.and_eq_true] at ok
    rw [find] at hit
    split at hit
    · exact il ok.1 hit
    · exact ir ok.2 hit

end Tree

def testMoment (l : List Target) (ms : List Nat) (v : Nat) :=
  ms.all (fun m => m < 16) && (moment l ms == v)

#print axioms Tree.sound
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
