import RetainOverlapSeries2752
import RetainTerminalTail2752
import RetainReverseFee2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open RetainPacked2752 RetainPacked2752.Products
set_option autoImplicit false

private theorem zeroWord (g : Nat → Nat) (b n : Nat) (h : RetainPacked2752.add g n = 0) :
    word b g n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RetainPacked2752.add] at h
    have e := ih (by omega)
    unfold word at *
    rw [RetainPacked2752.add, e, show g n = 0 by omega, Nat.zero_mul, Nat.zero_add]

def screened (D a L : Nat) (B : Tickets) (v : Nat) (g : Nat → Nat) :=
  if RetainPacked2752.add g (D+a+L+1) = 0 then fun _ : Nat => 0
  else reverseCorr D a L B v g

theorem screened_eq : screened = reverseCorr := by
  funext D a L B v g
  unfold screened
  split
  · rename_i h
    funext z
    simp only [reverseCorr, zeroWord g _ _ h, Nat.mul_zero, WarmDigits2752.digit]
    simp
  · rfl

def sharedTickets (q : Nat) (T : RetainPacked2752.Tables) (d : Fin 4) (m r b s p D : Nat) : Tickets :=
  fun v i y => RetainPacked2752.Overlap.shared q D y i (T.front d m r b)
    (fun big => T.rear r (RetainPacked2752.late (RetainPacked2752.limitAt q s p) v) v big i)

theorem sharedTickets_eq : sharedTickets = intervalTickets := by
  funext q T d m r b s p D v i y
  simp only [sharedTickets, intervalTickets, RetainPacked2752.Overlap.shared_eq]

def sharedNum (D a on L : Nat) (B : Tickets) (P : Prices) (ledger : List (List Nat)) :=
  dots L (fun z => RetainPacked2752.add (fun v =>
    screened D a L B v (shortRear on P ledger v) z) 16)

theorem sharedNum_eq (D a on L : Nat) (B : Tickets) (P : Prices) (ledger : List (List Nat)) :
    sharedNum D a on L B P ledger = reverseNum D a on L 16 B P (RetainPacked2752.basePrice ledger) := by
  have hr (v : Nat) := funext (shortRear_eq on P ledger v)
  simp only [sharedNum, reverseNum, screened_eq, hr]
  rfl

def sharedFee (q : Nat) (ledger : List (List Nat)) (T : RetainPacked2752.Tables) : RetainPacked2752.Tariff :=
  fun d m r b s p y h D =>
    if s+b ≤ q ∧ p+D ≤ b ∧ q-b+p ≤ h ∧ h+D ≤ q then
      tariffCeil q D (sharedNum D (q-b-s) (s+p) (b-p-D)
        (sharedTickets q T d m r b s p D) (ranksAt T s p y) ledger (h-(q-b+p)))
    else priceTables q ledger T d m r b s p y h D

theorem sharedFee_eq : sharedFee = reverseFee := by
  funext q ledger T d m r b s p y h D
  simp only [sharedFee, reverseFee, sharedTickets_eq, sharedNum_eq]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
