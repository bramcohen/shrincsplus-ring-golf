import Uniform2753Placement
namespace Uniform2753.Bridge.Tree.Source
open Alias29.Shortage (Ans)
open Alias29.SearchCost Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {D : Finset Query} {A J : Type} [Fintype A]

/-- All rows use a common address placement. Changes inside those addresses
leave the row parameters intact. -/
structure Family (D : Finset Query) (A J T : Type) where
  all : Placement D (A × J)
  param : (D → Ans) → A → T
  stable : ∀ x y, (∀ d, (∀ j, all.pick x j ≠ d) → y d = x d) → param y = param x

namespace Family
variable {T : Type} (p : Family D A J T)

def row (a : A) : Placement D J where
  pick x := ⟨fun j => p.all.pick x (a,j),fun _ _ h => (Prod.mk.inj ((p.all.pick x).injective h)).2⟩
  fixed x y h := by
    have e := p.all.fixed x y (fun d hd => h d (fun j => hd (a,j)))
    apply Function.Embedding.ext
    intro j
    exact congrArg (fun (f : A × J ↪ D) => f (a,j)) e

def read (x : D → Ans) (a : A) (j : J) := x (p.all.pick x (a,j))

theorem refresh (a : A) (x : D → Ans) (v : J → Ans) :
    let y := (p.row a).install x v
    p.param y = p.param x ∧ p.read y a = v ∧ ∀ b, b ≠ a → p.read y b = p.read x b := by
  intro y
  have outside : ∀ d, (∀ j, p.all.pick x j ≠ d) → y d = x d := by
    intro d hd
    exact dif_neg (not_exists.mpr fun j => hd (a,j))
  have fixed := p.all.fixed x y outside
  refine ⟨p.stable x y outside,?_,?_⟩
  · funext j
    rw [read,fixed]
    exact (p.row a).fresh x v j
  · intro b h
    funext j
    rw [read,read,fixed]
    apply dif_neg
    rintro ⟨k,hk⟩
    exact h (Prod.mk.inj ((p.all.pick x).injective hk)).1.symm

def failures (test : T → (J → Ans) → Prop) (x : D → Ans) :=
  Finset.univ.filter (fun a => test (p.param x a) (p.read x a))

theorem other (test : T → (J → Ans) → Prop) (a : A) (x : D → Ans)
    (v : J → Ans) (b : A) (h : b ≠ a) :
    b ∈ p.failures test ((p.row a).install x v) ↔ b ∈ p.failures test x := by
  obtain ⟨eq,_,rest⟩ := p.refresh a x v
  simp only [failures,Finset.mem_filter,eq,rest b h]

theorem own (test : T → (J → Ans) → Prop) (a : A) (x : D → Ans)
    (v : J → Ans) :
    a ∈ p.failures test ((p.row a).install x v) ↔ test (p.param x a) v := by
  obtain ⟨eq,self,_⟩ := p.refresh a x v
  simp only [failures,Finset.mem_filter,Finset.mem_univ,true_and,eq,self]
#print axioms other
#print axioms own
end Family
end
end Uniform2753.Bridge.Tree.Source
