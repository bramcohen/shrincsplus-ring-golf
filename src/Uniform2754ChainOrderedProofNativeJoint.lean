import Uniform2754ChainPrefixProofJointCost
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



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse

theorem eitherPaid {V W : (Fin n → Paired.Status) → ℚ} {P : Occurrence}
    (a : Native.Paid k n b c P V) (f : Native.Paid k n b c P W) :
    Native.Paid k n b c P (fun g => min (V g) (W g)) := by
  intro z s A T M g d inner packet sub
  dsimp only
  rcases le_total (V g) (W g) with h | h
  · rw [min_eq_left h]
    exact a z s A T M g d inner packet sub
  rw [min_eq_right h]
  exact f z s A T M g d inner packet sub

theorem lastMono (b : Fin 11) (c u : ℕ) {V W : (Fin n → Paired.Status) → ℚ}
    (h : ∀ g, V g ≤ W g) (i e : Bool) (g : Fin n → Paired.Status) :
    Native.last b c u V i e g ≤ Native.last b c u W i e g := by
  refine avgMono fun f => avgMono fun y => sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (h _) (branchPos ..)

def groupedLast (k : Fin 3) (p : Fin 44) (b : Fin 11) (c : ℕ) (merge : Bool) :=
  Native.last (n:=n) b c (Event.width k) (totalBill k p (grouped b.val merge))

def coarseLast (k : Fin 3) (p : Fin 44) (b : Fin 11) (c : ℕ) :=
  Native.last (n:=n) b c (Event.width k) (totalBill k p (coarse b.val))

theorem pricedJoint (p : Fin 44) (k : Fin 3) (i : Fin 28)
    (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4) (merge : Bool)
    (Q : ℕ → Scalar) (B : ℕ → Price) (C : Cuts)
    (rows : Detailed (Event.width k) (i.val+1) b Q B C)
    (pool : Pooled (Event.width k) (i.val+1) b B)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (B b.val))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c merge a e g ≤ Q b.val a e w) :
    Late.direct p k i ≤ scale k i * (Load.unitCap k * starting (Event.width k) (i.val+1) false (Q 0)) := by
  let V := totalBill (n:=i.val+1) k p (grouped b.val merge)
  let W := totalBill (n:=i.val+1) k p (coarse b.val)
  rw [directTotal]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale Load.commonPrice Load.common;positivity)
  refine Mixed.Coarse.nativeCost (Nat.succ_pos _) hc (deepTotal eq) (fun g => min (V g) (W g))
    (fun _ => le_min (positiveTotal ..) (positiveTotal ..))
    (eitherPaid (coveredTotal lo eq hc _) (coveredTotal lo eq hc _)) Q B C rows pool ?_ ?_
  · intro a e g w r h l t
    exact (lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=W)
      (fun _ => min_le_right ..) a e g).trans (cap a e g w r h l t)
  intro a e g w h
  exact (lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=V)
    (fun _ => min_le_left ..) a e g).trans (last a e g w h)
#print axioms pricedJoint
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
