import HeavyProfileQuote2752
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
  (rowFor paidCell replayLoss replay_loss)

def fastBill (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  let r := rowFor k n p.val
  moment (paidCell (n:=n) r cut) (fun d z => fastRate L p n d z.val)
    (fastTop L p n) (W k n) (replayLoss r cut (p.val+1))

def fastTicks (k : Fin 3) (n : ℕ) (p : Fin 44) (cut : ℕ) :=
  ∑ i : Fin 9, ⌈groups (degrees p n) (fastBill L k n p cut) i⌉₊

theorem fast_bill (k : Fin 3) (hi : n ≤ 45) (p : Fin 44) (cut : ℕ) :
    fastBill L k n p cut = routeBill L k n p cut := by
  have a : (fun d (z : Cell n) => fastRate L p n d z.val) =
      (fun d (z : Cell n) => RouteDigits.rate L p n d z.val) :=
    funext fun d => funext fun z => fast_eq L p hi z.property d
  have b : fastTop L p n = routeTop L p n := funext (fast_top L p hi)
  simp only [fastBill,routeBill,a,b]

theorem fast_ticks (k : Fin 3) (hi : n ≤ 45) (p : Fin 44) (cut : ℕ) :
    fastTicks L k n p cut = routeTicks L k n p cut := by
  rw [fastTicks,routeTicks,fast_bill L k hi]

theorem final_of_digits (ok : L.valid)
    (checks : ∀ k : Fin 3, ∀ u : Fin 17, ∀ t : Fin 8, ∃ cut : ℕ,
      fastTicks L k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤ dateCap k (u.val+29) (t.val+36)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j := by
  apply final_of_routes L ok
  intro k u t
  obtain ⟨cut,hc⟩ := checks k u t
  rw [fast_ticks L k (by omega : u.val+29 ≤ 45)] at hc
  exact ⟨cut,hc⟩

#print axioms fast_bill
#print axioms fast_ticks
#print axioms final_of_digits
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
