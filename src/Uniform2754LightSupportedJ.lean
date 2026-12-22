import Uniform2754LightFeeTable

/-! UNTESTED. Skip unreachable masks before looking up the triangular
fee kernel. Even inside the supported band a zero weight costs nothing. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def supportedPay (u k : ℕ) (H : Bool → ℕ) (q b n s : ℕ) (l m : Finset (Fin 4))
    (price : Unit → ℕ) :=
  if s+b+l.card ≤ q ∧ l.card*2 ≤ n ∧ n < 26+l.card*2 then
    lanePay (WideFinal.weight 5 u k H q b n s l m) price
  else 0

theorem supportedPay_eq (u k : ℕ) (H : Bool → ℕ) (q b n s : ℕ) (l m : Finset (Fin 4))
    (price : Unit → ℕ) :
    supportedPay u k H q b n s l m price =
      WideFinal.weight 5 u k H q b n s l m * price () := by
  unfold supportedPay
  split
  · exact lanePay_eq _ _
  · rename_i h
    simp only [WideFinal.weight, eligibleWeight, if_neg h, ite_self, zero_mul]

def supportedJ (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) (E L : ℕ)
    (d : Fin 4) (ii jj : ℕ) :=
  let H := fun t : Bool => if t then L else E
  let z := WideFinal.advance w E L
  ∑ s ∈ range (z.k+1), ∑ k ∈ range 16,
    let m := LightMaskList.maskOf k
    let due := Partial.due inc d m
    if d ∈ m ∧ (fst = false ∨ due.Nonempty) then
      supportedPay (Event.width i) w.k H q (q-z.k) (E+L) s due m (fun _ =>
        tableKernel T d m (q-z.k) s z.x
          (hotRows q d z 0 0) (quietRows q d z 0 0) ii jj)
    else 0

theorem supportedJ_eq (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool)
    (w : Window) (E L : ℕ) (d : Fin 4) (ii jj : ℕ) :
    supportedJ T i q inc fst w E L d ii jj = tableJ T i q inc fst w E L d ii jj := by
  simp only [supportedJ, supportedPay_eq, tableJ]

#print axioms supportedJ_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
