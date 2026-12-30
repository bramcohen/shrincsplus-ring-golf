import HeavyProfileDate2752
import HeavyCensusLookup2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace RouteDigits
open JointPrice
open _root_.Alias29.FastEnd
variable (L : Book)
open LargePort
variable {n : ℕ} {p : Fin 44}
open _root_.Uniform2752.Heavy.Final
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
  (rowFor)
open Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.CensusIndex (pass pass_eq census_eq)

def treeBill (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let r := rowFor k n p.val
  moment (Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.CensusIndex.census (n:=n) r cut) (fun d z => fastRate L p n d z.val)
    (fastTop L p n) (W k n) (pass r cut (p.val+1)).2

def treeTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  ∑ i : Fin 9, ⌈groups (degrees p n) (treeBill L k n p cut) i⌉₊

theorem tree_ticks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :
    treeTicks L k n p cut = fastTicks L k n p cut := by
  simp only [treeTicks,fastTicks,treeBill,fastBill,census_eq,pass_eq]

theorem final_of_index (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8, ∃ cut : ℕ,
      treeTicks L k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_of_digits L ok
  intro k u t
  obtain ⟨cut,hc⟩ := checks k u t
  rw [tree_ticks L k] at hc
  exact ⟨cut,hc⟩

#print axioms tree_ticks
#print axioms final_of_index
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
