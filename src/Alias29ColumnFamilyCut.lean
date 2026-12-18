import Alias29ColumnFamilyComplete
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Replay.Salted
open scoped Classical
abbrev Cut := ∀ i : Nat, Check i → (Block i → Ans) → Prop
variable (test : Cut) {D : Finset Query} {A : Type} {l : Nat} [Fintype A]
variable (t : Layer D A l)
def selected (x : D → Ans) := t.bad x |>.filter (fun a => test (t.profile a) (t.checks a x) (t.read x a))
def selectedRow (a : A) : Row (selected test t) l a where
  i := t.profile a
  hi := t.small a
  nt := t.nt a
  atLayer := t.atLayer a
  p := t.tape a
  c := t.checks a
  keep x v b ne h := by
    obtain ⟨bad,yes⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨(t.row a).keep x v b ne bad,?_⟩
    rw [t.stable,t.untouched ne] at yes
    exact yes
  fail x v h := (t.row a).fail x v (Finset.mem_filter.mp h).1
variable (cap : OpenSpace D) (ok : Contains D)
def fails (z : Seed D) : Failures :=
  let family := Fts.layers cap
  ⟨selected test (family.leaf z.1) z.2,selected test (family.branch z.1) z.2,
   selected test (family.suffix z.1) z.2,selected test (family.top z.1) z.2⟩
def forest : Forest (fails test cap) :=
  ⟨fun sk => selectedRow test ((Fts.layers cap).leaf sk),
   fun sk => selectedRow test ((Fts.layers cap).branch sk),
   fun sk => selectedRow test ((Fts.layers cap).suffix sk),
   fun sk => selectedRow test ((Fts.layers cap).top sk)⟩

theorem cutRefresh {g : Layout A l} (s : Source D g) (sk : SecretKey) (x : D → Ans) (r : Starts) :
    selected test (s.build cap) (fill ok sk x r) = selected test (s.build cap) x := by
  have h : ∀ a, (s.build cap).checks a (fill ok sk x r) = (s.build cap).checks a x :=
    fun a => s.hold a _ _ (goodSalt ok sk x r)
  simp only [selected,bad_refresh,h,read_refresh]
theorem cutSalt (sk : SecretKey) (x : D → Ans) (r : Starts) :
    fails test cap (sk,fill ok sk x r) = fails test cap (sk,x) := by
  simp only [fails,Fts.layers,make,cutRefresh]
theorem cutPrivate (sk : SecretKey) (x : D → Ans) (p : Private) :
    fails test cap (replaceLow sk p,x) = fails test cap (sk,x) := by
  simp only [fails,Fts.layers,make,high_new]
#print axioms forest
#print axioms cutSalt
end
end Alias29.Shortage.Keys.Family
