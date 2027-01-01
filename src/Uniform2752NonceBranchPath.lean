import Uniform2752NonceQuarterCase

/-! Keep the opposite child fixed while reading through the selected branch. See NonceCount2752.md. -/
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

variable {p : P} (o : Owner p) {s : Fin 6} (h : s.val < 2)
    (i j : Rank p s) (b : Bool) (H : Ring → Word)

def childSite := siteIndex p (branchSite o h b)

def pick (r u : Alphabet) (c : Bool) := if c then u else r

theorem pairReq (v : Tuple p) (a : Word) (f : Bool → Alphabet) (c : Bool)
    (atCell : v (branchCell o h i b) = a) (opp : f c = endValue o H v h i (!b)) :
    (paired p (childSite o h b) (hs o s h) b f).req H c a = pairRead o H v h i := by
  change joinPort p (hs o s h) b (f c)
    (eval H (trail p 1 (childSite o h b) 7) (project a)) = _
  rw [← atCell,opp]
  cases b <;> rfl

theorem routeEval (v : Tuple p) (a : Word) (f : Bool → Alphabet) (c : Bool)
    (atCell : v (branchCell o h i b) = a) (opp : f c = endValue o H v h i (!b)) (k : ℕ) :
    eval H (route p (childSite o h b) (hs o s h) b f k c) (project a) =
      hValue o H v h i k := by
  unfold hValue
  rw [← pairReq o h i b H v a f c atCell opp]
  unfold eval route
  rw [List.foldr_append]
  rfl

theorem constantTip (v : Tuple p) (a d : Word) (l : Rank p s) :
    endValue o H v h l (!b) = endValue o H
      (put (branchCell o h i b) (branchCell o h j b) v a d) h l (!b) := by
  unfold endValue
  rw [putOff _ _ _ _ _ (branchOff o h l i b) (branchOff o h l j b)]

theorem pairDistinct (v : Tuple p) (lt : i.val < j.val)
    (ev : ¬ Width.same (labels p H v) (testAt o i j lt 0)) :
    pairRead o H v h i ≠ pairRead o H v h j := by
  intro e
  apply ev
  unfold Width.same
  rw [dif_neg (show ¬ 0 < (testAt o i j lt 0).2.2.val by exact Nat.lt_irrefl 0)]
  refine ⟨h,?_⟩
  intro c
  change Width.tip (labels p H v) o s h i c = Width.tip (labels p H v) o s h j c
  rw [tipValue,tipValue]
  cases c
  · exact Fin.ext (congrArg (fun a : Ring => a.x.val) e)
  · exact Fin.ext (congrArg (fun a : Ring => a.y.val) e)

#print axioms pairReq
#print axioms routeEval
#print axioms constantTip
#print axioms pairDistinct
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
