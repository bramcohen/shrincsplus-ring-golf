import Uniform2754ChainRepairGapFreeLevy
import Uniform2754ChainRepairGapExactPaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

def residualTest (n j : ℕ) {i : Fin 63} (w : WindowPlan j i) (R : ℕ) (u : ℚ) : Prop :=
  Wave.residual n (firstU n) (j+12) w.depth R < R ∨
  ∃ (h : ℕ) (p : ℚ),0 < R ∧ 0 < h ∧ j+12+w.depth+h ≤ 46 ∧
    (R:ℤ)*size h ≤ 1024 ∧
    (Route n (j+1) 44 p ∨ (j+12+w.depth+h-1 ≤ 40 ∧ 0 ≤ p ∧
      ∃ v,Projected n 40 v ∧ FreeBook.invoice n (j+12+w.depth+h-1) (Coins.Integers.census v) ≤ p)) ∧
    ((Icc (0:ℤ) (w.width*size w.depth-R)).card:ℚ) * levy n R (j+12+w.depth) h * p ≤ u

theorem residualBill (lo : 29 ≤ n) (hi : n ≤ 73) {R : ℕ} {u : ℚ} (nu : 0 ≤ u)
    (q : loose 10 d.Q) (g : ∀ i,loose 10 (d.A i))
    (check : residualTest n j d.w R u) :
    d.residualPrice R ≤ d.prior * (∏ i,d.uplift i) * u := by
  have nn := mul_nonneg d.priorNN (prod_nonneg (s:=univ) (f:=d.uplift)
    (fun a _ => zero_le_one.trans (d.upliftOne a)))
  rcases check with short|⟨h,p,pos,len,tm,space,via,price⟩
  · exact (d.residualZero lo hi short).trans (mul_nonneg nn nu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price nn)
  rcases via with path|⟨time,np,v,cert,e⟩
  · exact d.pathLevy lo hi pos tm space path
  exact d.freeLevy lo hi pos len time space q g cert np e
#print axioms residualBill
end Plan

namespace Forest
open Paired.Forest
variable {b : Fin 11} {c : ℕ} {i : Fin 63}

theorem exactPaid (hj : 4*b.val+c<26)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (hc : c<4) (lo : 29 ≤ n) (hi : n ≤ 73)
    (V : (Fin n → Paired.Status) → ℕ → ℚ)
    (costs : ∀ (z : Core k) (s : Paired.Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
      (g g₀ : Fin n → Paired.Status) (d : Fin n → ℤ) (inner : Fin n) (T : Finset (Fin n))
      (p : Packet k A (routeOf k z) (4*b.val+c) M g d inner),
      Change b.val c g₀ g T →
      ∃ (R : ℕ) (u : ℚ) (J : Finset Layout) (W : Layout → ℚ),
        let F := singleRoster p hj w hw (b.val+1) s
        0 ≤ u ∧ Plan.residualTest n (4*b.val+c) w R u ∧
        (∀ a,key F a∈J) ∧
        (∀ a∈J,BillAt (geom F a) n (4*b.val+c) (b.val+1) R (partFee k g₀ b.val c T.card) u (W a)) ∧
        (∑ a∈J,W a) ≤ V g₀ T.card) :
    Paid k n b c (lengthEvent (4*b.val+c) i) V := by
  apply lowPaid hj w hw hc lo hi V
  intro z s A M g g₀ d inner T p change
  obtain ⟨R,u,J,W,nu,check,sub,fee,v⟩ := costs z s A M g g₀ d inner T p change
  refine ⟨R,u,J,W,nu,?_,sub,fee,v⟩
  intro a
  have pre : b.val+1 ≤ 10 := by omega
  exact (entry (singleRoster p hj w hw (b.val+1) s) a).d.residualBill lo hi nu
    (targetLoose pre s.2) (fun z => ownerLoose pre (A z) (fun j => s.1 j z)) check
#print axioms exactPaid
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

