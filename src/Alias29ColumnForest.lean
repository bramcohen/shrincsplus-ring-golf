import Alias29ColumnKeyLaws
namespace Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open Alias29.SearchCost
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 700000
set_option exponentiation.threshold 10000
variable {D : Finset Query} {A : Type} [Fintype A] {l : Nat}

/-- One layer. Lower layers may determine the actual addresses and which
nonce offers are legal. They must remain unchanged by same-layer writes. -/
structure Layer (D : Finset Query) (A : Type) (l : Nat) where
  profile : A → Nat
  small : ∀ a, profile a < 7
  nt : ∀ a, profile a ≠ 3
  atLayer : ∀ a, layer (profile a) = l
  tape : ∀ a, Placement D (Block (profile a))
  checks : ∀ a, (D → Ans) → Check (profile a)
  stable : ∀ a b x v, checks b ((tape a).install x v) = checks b x
  held : ∀ a b x v, (tape b).pick ((tape a).install x v) = (tape b).pick x
  separate : ∀ a b, b ≠ a → ∀ x i j, (tape a).pick x i ≠ (tape b).pick x j

namespace Layer
variable (t : Layer D A l)
def read (x : D → Ans) (a : A) := fun j => x ((t.tape a).pick x j)
def misses (x : D → Ans) (a : A) := rootFail (t.profile a) (t.checks a x).t (t.checks a x).s
  (parse (t.profile a) (t.read x a))
def bad (x : D → Ans) := univ.filter (t.misses x)
theorem mem (x : D → Ans) (a : A) : a ∈ t.bad x ↔ t.misses x a := by simp only [bad,mem_filter,mem_univ,true_and]

theorem untouched {a b : A} (ne : b ≠ a) (x : D → Ans) (v : Block (t.profile a) → Ans) :
    t.read ((t.tape a).install x v) b = t.read x b := by
  funext j
  unfold read
  rw [t.held]
  apply dif_neg
  rintro ⟨i,e⟩
  exact t.separate a b ne x i j e

def row (a : A) : Row t.bad l a where
  i := t.profile a
  hi := t.small a
  nt := t.nt a
  atLayer := t.atLayer a
  p := t.tape a
  c := t.checks a
  keep x v b ne h := by
    rw [t.mem,misses,t.stable,t.untouched ne] at h
    exact (t.mem x b).mpr h
  fail x v h := by
    have e : t.read ((t.tape a).install x v) a = v := by
      funext j
      unfold read
      rw [t.held]
      exact (t.tape a).fresh x v _
    rw [t.mem,misses,t.stable,e] at h
    exact h
end Layer
structure Layers (D : Finset Query) where
  leaf : SecretKey → Layer D P 0
  branch : SecretKey → Layer D Branch 1
  suffix : SecretKey → Layer D Tail 2
  top : SecretKey → Layer D (Fin 412) 3

def Layers.events (t : Layers D) (z : Seed D) : Failures :=
  ⟨(t.leaf z.1).bad z.2,(t.branch z.1).bad z.2,(t.suffix z.1).bad z.2,(t.top z.1).bad z.2⟩

def Layers.forest (t : Layers D) : Forest t.events :=
  ⟨fun sk => (t.leaf sk).row, fun sk => (t.branch sk).row,
    fun sk => (t.suffix sk).row,fun sk => (t.top sk).row⟩
#print axioms Layers.forest
end
end Alias29.Shortage.Keys
