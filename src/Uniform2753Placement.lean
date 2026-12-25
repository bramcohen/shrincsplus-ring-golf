import Uniform2753Reference
namespace Uniform2753.Bridge.Tree.Source
open Alias29.Shortage (Ans)
open Alias29.SearchCost Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.Match Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {D : Finset Query} {A : Type} [Fintype A] {i : Fin 3}
variable (s : Source (layout i) (offers (i.val+1)))

structure PlacementData (bad : (D → Ans) → Finset A) (a : A) where
  pick : Placement D (s.J ⊕ s.A)
  e : (D → Ans) → Uniform2753.Fold.Row.Ranking i.succ
  carry : (D → Ans) → ℕ
  fits : ∀ x, carry x < newCT (i.val + 1)
  keep : ∀ x v b, b ≠ a → b ∈ bad (pick.install x v) → b ∈ bad x
  misses : ∀ x v, a ∈ bad (pick.install x v) →
    valid (offers (i.val+1)) (s.xs (fun j => v (.inl j))) →
    let ranks := Uniform2753.Fold.Row.makeRanks i.succ (e x) (carry x) (fits x)
    lost (good ranks) (Uniform2753.Bridge.raw ranks) (fun k => v (.inr k)) (s.xs (fun j => v (.inl j))) 14

variable {s} {bad : (D → Ans) → Finset A} {a : A}
def PlacementData.site (d : PlacementData s bad a) : Site bad i a := by
  let _ := s.jf
  let _ := s.af
  refine { J := s.J ⊕ s.A
           Ω := s.J → Ans
           ι := s.A
           p := d.pick
           parse := s.parseAll
           data := fun x => s.physical (d.e x) (d.carry x) (d.fits x)
           keep := d.keep
           fail := ?_ }
  intro x v h
  by_cases ok : valid (offers (i.val+1)) (s.xs (fun j => v (.inl j)))
  · right
    change lost _ _ _ (List.map (Function.Embedding.refl s.A)
      (s.xs (fun j => v (.inl j)))) 14
    rw [show (⇑(Function.Embedding.refl s.A)) = id from rfl, List.map_id]
    exact d.misses x v h ok
  · exact .inl ok

structure Placed (g : Seed D → Failures) where
  leaf : ∀ sk i, Installed (fun t => (g (sk,t)).leaf) 0 i
  branch : ∀ sk i, PlacementData (reference 0) (fun t => (g (sk,t)).branch) i
  suffix : ∀ sk i, PlacementData (reference 1) (fun t => (g (sk,t)).suffix) i
  top : ∀ sk i, PlacementData (reference 2) (fun t => (g (sk,t)).top) i

def Placed.sites {g : Seed D → Failures} (s : Placed g) : Sites g :=
  ⟨s.leaf,fun sk a => (s.branch sk a).site,fun sk a => (s.suffix sk a).site,
    fun sk a => (s.top sk a).site⟩
#print axioms Placed.sites
end
end Uniform2753.Bridge.Tree.Source
