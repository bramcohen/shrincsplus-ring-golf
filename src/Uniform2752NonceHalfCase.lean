import Uniform2752NonceBranchPath

/-! Cover the half pair and unary tests by their fixed physical comparisons. See NonceCount2752.md. -/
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

theorem halfCase (h : s.val < 2) (d : Fin 8) :
    Covered g (testAt o i j lt d) := by
  obtain ⟨b,hd⟩ := differing i j lt
  let x := branchCell o h i b
  let y := branchCell o h j b
  have ne : x ≠ y := fun e => hd (congrArg (fun a : Nonces p => a.2.val) e)
  let q := childSite o h b
  let t := hs o s h
  rcases d with ⟨_|k,hk⟩
  · let plan := fun r u => paired p q t b (pick r u)
    refine ⟨fun r u => some ((plan r u).comparison g),fun c book z => ⟨x,y,ne,.inr ?_⟩⟩
    intro v
    let H := g.word z
    let r := endValue o H v h i (!b)
    let u := endValue o H v h j (!b)
    refine ⟨r,u,_,book r u,?_⟩
    intro a d ev
    let w := put x y v a d
    have e₁ := pairReq o h i b H w a (pick r u) false (putLeft x y v a d)
      (constantTip o h i j b H v a d i)
    have e₂ := pairReq o h j b H w d (pick r u) true (putRight x y ne v a d)
      (constantTip o h i j b H v a d j)
    apply (plan r u).hit g z a d
    · rw [show (plan r u).req (g.word z) false a = _ from e₁,
        show (plan r u).req (g.word z) true d = _ from e₂]
      exact pairDistinct o h i j H w lt ev.2
    · rw [show (plan r u).req (g.word z) false a = _ from e₁,
        show (plan r u).req (g.word z) true d = _ from e₂]
      have e := ev.1
      simp only [Width.equal,Width.matchesAt,testAt,labels,dif_pos h] at e
      exact e
  have h7 : k < 7 := by omega
  let plan := fun r u => halfPlan p q t b (pick r u) k h7
  refine ⟨fun r u => some ((plan r u).comparison g),fun c book z => ⟨x,y,ne,.inr ?_⟩⟩
  intro v
  let H := g.word z
  let r := endValue o H v h i (!b)
  let u := endValue o H v h j (!b)
  refine ⟨r,u,_,book r u,?_⟩
  intro a d ev
  let w := put x y v a d
  let step := stepPort p 0 (halfSite t) k
  have e₁ : (plan r u).req (g.word z) false a = step (hValue o H w h i k) :=
    congrArg step (routeEval o h i b H w a (pick r u) false (putLeft x y v a d)
      (constantTip o h i j b H v a d i) k)
  have e₂ : (plan r u).req (g.word z) true d = step (hValue o H w h j k) :=
    congrArg step (routeEval o h j b H w d (pick r u) true (putRight x y ne v a d)
      (constantTip o h i j b H v a d j) k)
  apply (plan r u).hit g z a d
  · rw [e₁,e₂]
    intro e
    have prev : hValue o H w h i k ≠ hValue o H w h j k := by
      simpa only [Width.same,Width.matchesAt,testAt,labels,dif_pos h,
        dif_pos (Nat.zero_lt_succ k),Nat.add_sub_cancel] using ev.2
    exact prev (step.injective e)
  · rw [e₁,e₂]
    have e := ev.1
    simp only [Width.equal,Width.matchesAt,testAt,labels,dif_pos h] at e
    exact e

theorem coverage (t : (width p).Test) : Covered g t := by
  rcases t with ⟨a,⟨s,⟨j,i⟩⟩,d⟩
  let l : Rank p s := ⟨i.val,lt_trans i.isLt j.isLt⟩
  rcases lt_or_ge s.val 2 with h|h
  · exact halfCase g a l j i.isLt h d
  · exact quarterCase g a l j i.isLt h d

def physicalBook : Catalog Z (B × Tab D) :=
  fun idx => (coverage g (p := idx.1) idx.2.1).choose idx.2.2.1 idx.2.2.2

theorem allComparisons (z : Z) (ok : ¬ bad (physicalBook g) z) (p : P) :
    (∑ v, ind (repeatsAt (labels p (g.word z)) v)) ≤
      Fintype.card (Tuple p) * (119808 * Short2755.Windows.floorQ : ℚ) := by
  apply orderedBound (physicalBook g) z ok
  intro t
  exact (coverage g t).choose_spec (physicalBook g) (fun _ _ => rfl) z

#print axioms halfCase
#print axioms coverage
#print axioms allComparisons
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
