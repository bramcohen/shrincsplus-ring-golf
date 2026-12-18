import Uniform2754ChainRadiusProofJointShiftPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

def surfaceFlags (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) :=
  (univ : Finset Flags).filter fun a => legalFlag n w E L a ∧
    (a 4).toNat + (a 5).toNat ≤ (if d.val ≤ 1 then w.z else 0)

theorem surfaceOK {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (ed : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq) :
    flags freq ∈ surfaceFlags n d w E L ∧
    mass (upperProfile n d w E L (flags freq)) (fun _ => 1) = n-w.k-E-L ∧
    mass (upperProfile n d w E L (flags freq)) (fun c => c.2.2.2) = w.x := by
  obtain ⟨eb,ea⟩ := envelopeSizes P ed
  have n1 := P.count
  have n2 := P.hot
  have e : mass freq (fun c => c.2.2.2) = tierSize freq 1 := by
    simp [mass,tierSize,ten,tier]
  refine ⟨mem_filter.mpr ⟨mem_univ _,Bands.Cohorts.ChainRim.Radius.allowFlag P,?_⟩,
    eb.trans (by omega),ea.trans (e.trans n2)⟩
  have p := congrFun ed (1,0,4,0)
  have q := congrFun ed (1,0,8,0)
  simp only [LatePair.decode] at p q
  have h := P.cold
  obtain ⟨_,_,_,z⟩ := sizes freq
  omega

def upperLanes (S : Finset Flags) (G : Flags → Code → ℕ) (b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      let a := S.sup fun f => laneWord (coldGroups (G f)) 0 (p-t) (D-k)
      let h := S.sup fun f => laneWord (hotGroups (G f)) 1 t k -
        laneWord (quietGroups (G f)) 1 t k
      let c := S.sup fun f => laneWord (quietGroups (G f)) 1 t k
      a*(h*F p t false D k + c*F p t true D k)

theorem ownerLanes (S : Finset Flags) (G : Flags → Code → ℕ) (b A : ℕ) (F : OwnerFee)
    (a : Flags) (h : a ∈ S) :
    ownerPrice b A (G a) F ≤ upperLanes S G b A F := by
  unfold upperLanes ownerPrice
  refine sum_le_sum fun p _ => sum_le_sum fun t _ =>
    sum_le_sum fun D _ => sum_le_sum fun k _ => ?_
  exact Nat.mul_le_mul (Finset.le_sup (f:=fun f => laneWord (coldGroups (G f)) 0 (p-t) (D-k)) h)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Finset.le_sup
      (f:=fun f => laneWord (hotGroups (G f)) 1 t k - laneWord (quietGroups (G f)) 1 t k) h))
      (Nat.mul_le_mul_right _ (Finset.le_sup (f:=fun f => laneWord (quietGroups (G f)) 1 t k) h)))

def surfaceBill (R u : ℕ) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ) :=
  let b := n-w.k-E-L
  let H := fun t : Bool => if t then L else E
  ∑ s ∈ range (populationSize w.k H+1),
    upperLanes (surfaceFlags n d w E L) (upperProfile n d w E L) b w.x (fun p t a D j =>
      ∑ m ∈ Paired.Duty.selected d inc fst,
        let l := Partial.due inc d m
        eligibleWeight u w.k H n b (E+L) s l m * chosenFees R n d m l.card b s w.x p t a D j)

theorem surfaceBound {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (P : Possible n d w E L freq) (ed : LatePair.decode (n-w.k-E-L) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq)
    (R u : ℕ) (inc fst : Bool) :
    pooled R u w.k (fun t => if t then L else E) n d inc fst (E+L)
      (upperProfile n d w E L (flags freq)) ≤ surfaceBill R u n d inc fst w E L := by
  obtain ⟨ha,eb,ea⟩ := surfaceOK P ed
  simp only [pooled,surfaceBill,eb,ea]
  exact sum_le_sum fun s _ => ownerLanes _ (upperProfile n d w E L) _ _ _ _ ha

#print axioms surfaceBound
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
