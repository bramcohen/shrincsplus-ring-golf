import Uniform2752NonceRankMap

/-! Identify the first quarter equality with a nonce or a physical unary comparison. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

variable {D : Finset Query} {Z B : Type} [Fintype Z] (g : Grid Z B D)
    {p : P} (o : Owner p) {s : Fin 6} (i j : Rank p s) (lt : i.val < j.val)

def testAt (lt : i.val < j.val) (d : Fin 8) : (width p).Test :=
  (o,⟨s,⟨j,⟨i.val,lt⟩⟩⟩,d)

def Covered (t : (width p).Test) : Prop :=
  ∃ book : Alphabet → Alphabet → Option (Comparison Z (B × Tab D)),
    ∀ c : Catalog Z (B × Tab D), (∀ r u, c ⟨p,t,r,u⟩ = book r u) →
      ∀ z, Witness c z t (firstAt (labels p (g.word z)) t)

theorem quarterCase (h : 2 ≤ s.val) (d : Fin 8) :
    Covered g (testAt o i j lt d) := by
  have ne : cell o h i ≠ cell o h j :=
    fun e => (ne_of_lt lt) (congrArg (fun a : Nonces p => a.2.val) e)
  have hn := Nat.not_lt.mpr h
  rcases d with ⟨_|k,hk⟩
  · refine ⟨fun _ _ => none,fun c _ z => ⟨_,_,ne,.inl ?_⟩⟩
    intro v ev
    have eq := ev.1
    simp only [Width.equal,Width.matchesAt,testAt,labels,dif_neg hn] at eq
    exact eq
  have h7 : k < 7 := by omega
  let plan := quarterPlan p (siteIndex p (qs o s h)) k h7
  refine ⟨fun _ _ => some (plan.comparison g),fun c book z => ⟨_,_,ne,.inr ?_⟩⟩
  intro v
  refine ⟨0,0,_,book 0 0,?_⟩
  intro a b ev
  have eq : qValue o (g.word z) (put (cell o h i) (cell o h j) v a b) h i (k+1) =
      qValue o (g.word z) (put (cell o h i) (cell o h j) v a b) h j (k+1) := by
    simpa only [Width.equal,Width.matchesAt,testAt,labels,dif_neg hn] using ev.1
  have prev : qValue o (g.word z) (put (cell o h i) (cell o h j) v a b) h i k ≠
      qValue o (g.word z) (put (cell o h i) (cell o h j) v a b) h j k := by
    simpa only [Width.same,Width.matchesAt,testAt,labels,dif_neg hn,
      dif_pos (Nat.zero_lt_succ k),Nat.add_sub_cancel] using ev.2
  simp only [qValue,putLeft,putRight _ _ ne] at eq prev
  apply plan.hit g z a b
  · exact fun e => prev ((stepPort p 1 (siteIndex p (qs o s h)) k).injective e)
  · exact eq

#print axioms quarterCase
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
