import Uniform2754HighSourceCoarse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
section
open Finset
open scoped Classical
theorem chooseMoment {D : Type} [Fintype D] {n : ℕ} (S : Finset (Fin n)) (p c : D → ℚ) :
    (∑ M : Fin n → D, (∏ a, p (M a)) * ∏ a ∈ S, c (M a)) =
      (∑ d, p d)^(n-S.card) * (∑ d, p d * c d)^S.card := by
  let f := fun a d => p d * (if a∈S then c d else 1)
  have mul (M : Fin n → D) :
      (∏ a, p (M a)) * ∏ a ∈ S, c (M a) = ∏ a, f a (M a) := by
    unfold f
    rw [prod_mul_distrib,←prod_filter]
    simp
  simp only [mul]
  rw [←Fintype.prod_sum f,←prod_sdiff (subset_univ S)]
  have off (a : Fin n) (ha : a∈univ \ S) : (∑ d, f a d) = ∑ d, p d := by
    simp [f,(mem_sdiff.mp ha).2]
  have on (a : Fin n) (ha : a∈S) : (∑ d, f a d) = ∑ d, p d*c d := by simp [f,ha]
  rw [prod_congr rfl off,prod_congr rfl on,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

theorem mixMoment {D : Type} [Fintype D] (n j : ℕ) (p c : D → ℚ) :
    (∑ M : Fin n → D, (∏ a, p (M a)) * orderedCost univ (fun a => c (M a)) j) =
      n.descFactorial j * (∑ d, p d)^(n-j) * (∑ d, p d*c d)^j := by
  simp only [orderedCost,subsetCost,mul_sum]
  rw [sum_comm]
  have one (S : Finset (Fin n)) (hs : S∈univ.powersetCard j) :
      (∑ M : Fin n → D, (∏ a, p (M a)) * ((j.factorial:ℚ) * ∏ a ∈ S, c (M a))) =
      (j.factorial:ℚ) * ((∑ d, p d)^(n-j) * (∑ d, p d*c d)^j) := by
    have z := chooseMoment S p c
    rw [(mem_powersetCard.mp hs).2] at z
    rw [←z,mul_sum]
    apply sum_congr rfl
    intro M _
    ring
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring
#print axioms mixMoment
end

open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) {n i h : ℕ} (x : Ticket)

def multiplier (i : ℕ) (m : Mode i) : ℚ :=
  if m=some none then 2 else if m=none then 1 else baseFee (i+1) (time m) * priorFee (gap m)

def singleFee (i : ℕ) (m : Mode i) := multiplier i m * (degreeScale k.val (i+1)/2048)

theorem classFee (hn : 0<n) (hi : i<44) (M : Fin n → Mode i) (a : Fin n) :
    (classification k x hn hi M).fee a = singleFee k i (M a) := by
  simp [Incoming.fee,Incoming.rate,baseRate,classification,singleFee,multiplier]

def singleMass (i : ℕ) := ∑ m : Mode i, probability (track k x i m)
def singleMarked (i : ℕ) := ∑ m : Mode i, probability (track k x i m)*singleFee k i m

def onePattern (n i : ℕ) (u : Pattern) :=
  n.descFactorial u.degree * singleMass k x i^(n-u.degree) *
    singleMarked k x i^u.degree * sizeFactor u.route.length * (1/2:ℚ)^u.bits

theorem sumStates (hn : 0<n) (hi : i<44) (hh : h≤11) :
    (∑ M : Fin n → Mode i, (classification k x hn hi M).bill hh) =
      ∑ u ∈ (menu k n i h hh x).image code, onePattern k x n i u := by
  simp only [Incoming.bill,historyProb]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  unfold onePattern singleMass singleMarked
  rw [←mixMoment n u.degree (fun m => probability (track k x i m)) (singleFee k i),sum_mul,sum_mul]
  apply sum_congr rfl
  intro M _
  have z : (classification k x hn hi M).fee = fun a => singleFee k i (M a) :=
    funext (classFee k x hn hi M)
  rw [z]
  ring

def collapsed (n i : ℕ) (hh : h≤11) := Load.unitCap k *
  avg (fun y => ∑ u ∈ (menu k n i h hh y).image code, onePattern k y n i u)

theorem collapseStage (hn : 0<n) (hi : i<44) (hh : h≤11) :
    stage k hn hi hh = collapsed k n i hh := by
  simp only [stage,collapsed,sumStates]

theorem collapsedBound (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ collapsed k n i hh :=
  (completeStage k hn hi hh last).trans_eq (collapseStage k hn hi hh)
#print axioms collapsedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
