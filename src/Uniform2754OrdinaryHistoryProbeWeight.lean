import Uniform2754OrdinaryHistoryProbeForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Debt
abbrev Table := Panel.Slots
def represent (s : Table) : Panel.Mask := fun d => d ∈ s
def maskOf (m : Panel.Mask) : Table := univ.filter m
theorem byTable (m : Panel.Mask) (f : Panel.Mask → ℚ) :
    f m = ∑ s : Table,Masks.ind (Panel.finished (fun d => d ∉ s) m) * f (represent s) := by
  have e (s : Table) : Panel.finished (fun d => d ∉ s) m ↔ s=maskOf m := by
    simp only [Panel.finished,maskOf,Finset.ext_iff,mem_filter,mem_univ,true_and,not_not]
    exact forall_congr' fun _ => iff_comm
  have h : represent (maskOf m) = m := by
    funext d
    simp [represent,maskOf]
  simp [e,Masks.ind,h]

variable {n : ℕ} (k : Fin 3) (a : Roster n) (i : Fin 11)
def mass (s : Table) :=
  Panel.grouped i (fun d => d ∉ s) (fun _ => False)
    (Panel.frequency (Panel.slotsAt k a i))

theorem massExact (s : Table) :
    avg (fun p => Masks.ind (Panel.finished (fun d => d ∉ s)
      (fun d => localWin k a i d p))) = mass k a i s := by
  have e (r) :
      Panel.iterate (fun d => d ∉ s) n (winMask k a i r) (fun _ => False) =
      (∑ S ∈ univ.powerset,(Panel.signAt (fun d => d ∉ s) S * Panel.silentAt (fun _ => False) S) *
        ∏ z,Panel.chance i r z S ^ Panel.frequency (Panel.slotsAt k a i) z) := by
    rw [Panel.maskSeries,Panel.signedMask]
    apply sum_congr rfl
    intro S _
    rw [←Panel.group (Panel.slotsAt k a i) (fun z => Panel.chance i r z S)]
    simp only [Panel.chance,Panel.slotsAt,mem_filter,mem_univ,true_and]
    rfl
  rw [mass,Panel.grouped,avgProd,Paired.swapAvg]
  simp_rw [←e,Panel.foldMasks,false_or]
  rfl

def byTablePrice (f : Panel.Mask → ℚ) :=
  ∑ s : Table,mass k a i s * f (represent s)

theorem exactTable (f : Panel.Mask → ℚ) :
    avg (fun p => f (fun d => localWin k a i d p)) = byTablePrice k a i f := by
  unfold byTablePrice
  simp_rw [←massExact,byTable (fun d => localWin k a i d _) f]
  unfold avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro s _
  rw [←sum_mul,div_mul_eq_mul_div]

#print axioms exactTable
end Debt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
