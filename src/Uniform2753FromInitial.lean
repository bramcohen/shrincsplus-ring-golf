import Uniform2753TableStart
import Uniform2753FiniteOpen
import Uniform2753PaidPacket
import Uniform2754LateIncompleteDirect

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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
open Reentry.Paired.Forest.Single.Prefix.Mixed.Combine
def tariff (n j g : ℕ) (L : Finset Boundary) (M : ℕ → ℚ) :=
  (∑ u ∈ L, gapAmount g M u) * leafFactor n (j+1)

def point (r d : ℕ) : ℚ := if r=d then 1 else 0

theorem tariffPos (n j g : ℕ) (L : Finset Boundary) (r : ℕ) :
    0 ≤ tariff n j g L (point r) :=
  mul_nonneg (sum_nonneg fun u _ => mul_nonneg (flaggedNN g u)
    (gapShiftNN g _ (fun d => by unfold point; split <;> norm_num)))
    (by unfold leafFactor; positivity)

theorem tariffMix (n j g : ℕ) (L : Finset Boundary) (M : ℕ → ℚ)
    (vanish : ∀ r, n < r → M r = 0) :
    tariff n j g L M =
      mix (range (n+1)) (fun r => tariff n j g L (point r)) M := by
  have idM (d : ℕ) : M d = mix (range (n+1)) M (fun r => point r d) := by
    by_cases h : d ≤ n
    · simp [Reentry.Paired.Forest.Single.Prefix.Mixed.Combine.mix,point,mem_range.mpr (Nat.lt_succ_of_le h)]
    · simp [Reentry.Paired.Forest.Single.Prefix.Mixed.Combine.mix,point,vanish d (by omega)]
  have eq : tariff n j g L M = mix (range (n+1)) M (fun r => tariff n j g L (point r)) := by
    conv => lhs; arg 5; rw [show M = (fun d => mix (range (n+1)) M (fun r => point r d)) from funext idM]
    unfold tariff
    rw [mul_comm]
    simp only [gapAmount,gapShifted,Tilt.binomial,mulMix,sumMix,divMix]
    unfold Reentry.Paired.Forest.Single.Prefix.Mixed.Combine.mix
    exact sum_congr rfl fun r _ => by dsimp only; rw [mul_comm (leafFactor _ _)]
  rw [eq]
  exact sum_congr rfl fun _ _ => mul_comm ..
#print axioms tariffMix
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
open Reentry.Paired.Forest.Single.Prefix.Mixed.Combine
theorem compareTariff (n j g : ℕ) (L : Finset Boundary) (M : ℕ → ℚ) (A : ℚ) (R : ℕ → ℚ)
    (up : ∀ r ≤ n, A * R r ≤ M r) :
    A * mix (range (n+1)) (fun r => tariff n j g L (point r)) R ≤
      tariff n j g L (confined n M) := by
  rw [tariffMix n j g L (confined n M) (fun r hr => if_neg (by omega)),mulMix]
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (tariffPos _ _ _ _ _)
  have small : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [show confined n M r = M r from if_pos small]
  exact up r small
#print axioms compareTariff
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Reentry.Paired.Forest.Single Reentry.Paired.Forest.Single.Prefix
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.OpenPacket
open Mixed Mixed.Combine
variable {K : Type} [DecidableEq K]

theorem quoteVanish (k : Fin 3) (j : ℕ) (tag : Paired.Status → K)
    (f : Fin n → Paired.Status) (r : ℕ) (hr : n < r) :
    packetQuote k j tag f r = 0 := by
  unfold packetQuote orderedCost subsetCost
  rw [powersetCard_eq_empty.mpr (by simpa using hr),sum_empty,mul_zero,mul_zero]

theorem fromInitial (cell : PooledRows.Cell) (b : Fin 11) (c : ℕ) (hc : c < 4)
    (lo : 32 ≤ 4*b.val+c) (hi : 4*b.val+c < 34)
    (tag : Paired.Status → K) (R : ℕ → ℚ)
    (M : ℕ → ℚ) (nn : ∀ r ≤ cell.2.val+1, 0 ≤ M r)
    (price : ∀ r ≤ cell.2.val+1, Mixed.Combine.initial (Event.width cell.1) b
      (Native.last b c (Event.width cell.1) (fun (f : Fin (cell.2.val+1) → Paired.Status) =>
        packetQuote cell.1 (4*b.val+c) tag f r)) ≤ R r)
    (top : ∀ r ≤ cell.2.val+1, Load.unitCap cell.1 * R r ≤ M r) :
    DirectOpen cell (4*b.val+c) M := by
  refine ⟨nn,?_⟩
  intro g hg L cap
  let n := cell.2.val+1
  let j := 4*b.val+c
  let V := fun (r : ℕ) (f : Fin n → Paired.Status) => packetQuote cell.1 j tag f r
  let a := fun r => tariff n j g L (point r)
  have small := (mem_Icc.mp hg).2
  have pay := paidPacket b c j g rfl lo hi (by omega) cap tag
  refine (Mixed.Phys.nativeCostExact (Nat.succ_pos _) hc (fun _ _ e => e.1.1)
    _ (openingCostNN j g L (quoteNN tag)) pay).trans ?_
  have eq : openingCost j g L (packetQuote (n:=n) cell.1 j tag) =
      fun f => Mixed.Combine.mix (range (n+1)) a (fun r => V r f) := by
    funext f
    exact tariffMix n j g L _ (quoteVanish cell.1 j tag f)
  rw [eq]
  rw [Mixed.Combine.lastMix,Mixed.Combine.initialMix]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos _))
    (compareTariff n j g L M _ R top)
  exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
    (price r (Nat.lt_succ_iff.mp (mem_range.mp hr))) (tariffPos _ _ _ _ _)
#print axioms fromInitial
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
