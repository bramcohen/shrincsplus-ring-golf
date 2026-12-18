import Uniform2754HighSourceOrbitBackward
import Uniform2754HighSourceOrbitArchive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 19500

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)

def keepFirst (F : Bucket (n-3) → Ticket → ℚ) (z : Ticket) (b : Bucket n) :=
  Masks.ind (priorFirst (n:=n) k i y (orbitLeftover b))*F (orbitLeftover b) z

theorem keepMean (F : Bucket (n-3) → Ticket → ℚ) :
    avg (fun b : Bucket n => avg (fun z => keepFirst k i y F z b)) =
      avg (fun r => Masks.ind (priorFirst (n:=n) k i y r)*avg (F r)) := by
  rw [←restAverage n]
  apply congrArg avg
  funext w
  exact avgMultiple _ _

def remainderBill (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3)) : Ticket → Demands u C n :=
  fun z a d s e g j => keepFirst k i y (fun r w => F w a d s e g j r) z

theorem residualBudget (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (p : ℕ → ℚ) (x : Bucket 3) (F : Ticket → Demands u C (n-3))
    (each : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      let fee := avg fun r => Masks.ind (priorFirst (n:=n) k i y r) *
        avg (fun z => F z a d s e g j r)
      0 ≤ fee ∧ (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 * fee) ≤
        p (a+u.extra)*dated u a d*(C a d s e).w j) :
    prefixBill k i y u p C (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  intro a d h s e m g j live
  unfold blend remainderBill
  rw [keepMean]
  exact each a d h s e m g j live

theorem activeBill (early : i<8) (s : Shape) (x : Bucket 3) (b : Bucket n) (v : Bool)
    (z : Ticket) (h : 0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z)
    (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3)) (w : Parts) :
    availableRoutes s k y i u C (remainderBill (n:=n) k i y u C F z) x b w ↔
      availableRoutes s k y i u C (F z) x (orbitLeftover b) w := by
  have l := firstOnRest b k i hn hi y s x early h
  simp only [availableRoutes,supplied,remainderBill,keepFirst,
    show Masks.ind (priorFirst (n:=n) k i y (orbitLeftover b))=1 by simp [Masks.ind,l],one_mul]

theorem meanScore (u : Joint.Query) (p : Ticket → ℕ → ℚ) (G : Joint.Grid) :
    avg (fun w => score u (p w) G)=score u (fun f => avg (fun w => p w f)) G := by
  unfold score
  rw [avgFinite]
  refine sum_congr rfl fun f _ => ?_
  unfold avg
  rw [←sum_mul,div_mul_eq_mul_div]

variable {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)
    (M : ∀ y j,Replay k i (R y j))

theorem prefixScore {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i hn hi y (R y))
    (U : J → Joint.Query) (G : J → Joint.Grid)
    (same : ∀ y j,archiveScore k i (R y j) (M y j)=score (U j) (R y j).p (G j))
    (ok : ∀ j,(U j).grant.ok) (valid : ∀ j,Joint.valid (G j))
    (p : J → ℕ → ℚ) (ceil : ∀ j f,avg (fun y => (R y j).p f) ≤ p j f) :
    occurrenceCost (selectedThree i h hh) k n ≤
      Load.unitCap k * ∑ j,score (U j) (p j) (G j) := by
  refine (invoicedArchive k i hn hi R hh lo early P M).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [avgSeries]
  apply sum_le_sum
  intro j _
  simp_rw [same]
  rw [meanScore]
  apply scoreMono (U j) (ok j) _ (valid j) (ceil j) (fun _ _ _ _ _ => le_rfl)
  intro f
  rw [←avgConst (A:=Ticket) 0]
  exact avgMono (fun y => (R y j).nn f)
#print axioms prefixScore
#print axioms residualBudget
#print axioms activeBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
