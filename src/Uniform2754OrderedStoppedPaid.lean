import Uniform2754OrderedStoppedRoute
import Uniform2754ChainOrderedProofNativePaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]

open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

def stopCoeff (p : Fin 44) (d a b : ℕ) :=
  ∑ g ∈ templates (span p.val) d, (d.factorial:ℚ) * carrierEnd p g a b

theorem stopCoeffNN (p : Fin 44) (d a b : ℕ) : 0 ≤ stopCoeff p d a b := by
  refine sum_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) ?_
  have h : 0≤(2:ℚ)^(36-(p.val+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold carrierEnd
  exact div_nonneg (add_nonneg (skewNN ..) (mul_nonneg h
    (add_nonneg (skewNN ..) (mul_nonneg (by norm_num) (skewNN ..))))) (by positivity)

def stopLine (p : Fin 44) (d : ℕ) (V : Multiset Rates) :=
  evaluate V (stopCoeff p d) d 0 0

theorem stopEq (p : Fin 44) (m : Fin 9) (B : Multiset Rates) :
    stopLine p (m.val+3) B=Stopping.basketCost p m B := by
  unfold stopLine stopCoeff
  exact linearEval _ (fun _ => ((m.val+3).factorial:ℚ)) (carrierEnd p) B _ _ _

variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
def stopAmount (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K) (C : Multiset K) :=
  stopLine p m (C.map (ceilingRates k p.val s m tag))

theorem stopAmountNN (k : Fin 3) (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K) (C : Multiset K) :
    0 ≤ stopAmount k p s m tag C := by
  have h : ∀ a ∈ C.map (ceilingRates k p.val s m tag), Nonnegative a := by
    intro a e
    obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp e
    exact ratePos ..
  exact evalNN _ (stopCoeffNN p m) h m 0 0

theorem stopAmountLe (p : Fin 44) (s m : ℕ) (tag : Paired.Status → K)
    (packet : LivePacket k A w p.val M g d inner)
    (pre : Paired.Forest.Prefix (p.val+1) w (Event.path k x))
    (range : s=36 ∨ s=40 ∨ s=44) :
    stopLine p m (picked s m (packet.population p.isLt pre)) ≤
      (∏ i, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i):ℚ))*stopAmount k p s m tag (groups tag g) := by
  rw [nativeEq packet p.isLt pre s m range,stopAmount,groups,Multiset.map_map]
  let a i : Offer := (g i,distance (g i) (d i))
  have nn (i) : 0 < charge (a i) := Nat.cast_pos.mpr (feasible packet i).2
  exact compareFold (univ : Finset (Fin n)) (fun i => menuRate k p.val s m (a i))
    (fun i => ceilingRates k p.val s m tag (tag (g i))) (fun i => charge (a i))
    (fun _ => formNN ..) (fun _ => ratePos ..) (fun i => (nn i).le)
    (fun i => dominates _ _ _ _ tag _ (feasible packet i).1 (nn i))
    (stopCoeff p m) (stopCoeffNN p m) m 0 0
#print axioms stopAmountLe

def stopQuote (k : Fin 3) (m : ℕ) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :=
  stopAmount k 35 36 m tag (groups tag g)

theorem paidStopped (ord : ordered 35 m) (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n 8 3
      (completeClass 35 (span 35) (span_le 35) m) (stopQuote k (m.val+3) tag) := by
  intro z s A T M g d inner packet sub
  refine Stopping.physicalPaid ord s packet sub (stopAmountNN ..) ?_
  intro x pre
  refine (Stopping.bill _ ord).trans ?_
  rw [at36Eq,←stopEq]
  exact stopAmountLe 35 36 (m.val+3) tag packet pre (by simp)
#print axioms paidStopped
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
