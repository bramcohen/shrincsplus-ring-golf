import TrioDistribution
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable (T : ℕ → ℚ → ℚ) (i : Fin 31) (B : Helpers i) (R : Matrix (load i)) (p q : Phys)
def retained := T (Trio.number i B R p) (Trio.direct i B R p)
def exactTerm := retained T i B R p * retained T i B R q *
    GG i B (dest i p) (dest i q) / (4*d .equal)
def fullSiblings := ∑ x, exactTerm T i B R x (mate x)
def fullEarlier := ∑ x, ∑ y, if frontKey 2 x = frontKey 2 y then 0 else exactTerm T i B R x y
def fullBill := bill (dest i) (retained T i B R) (GG i B)
def exactFee (z : ℚ) (k l : ℕ) := T k z * T l z * (Cert.exactMean k * Cert.exactMean l) / (4*d .equal)
def exactCoin := coin (contacts i p B).card (exactFee T (joined i B R p))
def allCoins := ∑ x, exactCoin T i B R x

theorem termFee : exactTerm T i B R p (mate p) =
    exactFee T (joined i B R p) (Trio.number i B R p) (Trio.number i B R (mate p)) := by
  have e (t : Phys) : m i B (dest i t) = Cert.exactMean (Trio.number i B R t) :=
    congrArg Cert.exactMean (Rank.stable i B R (dest i t)).symm
  have h := sibling i p
  rw [exactTerm,GG,if_neg h.distinct,mom,mom,e,e,exactFee]
  have zero : Cert.exactMean 0 = 0 := by decide +kernel
  by_cases hp : Trio.number i B R p = 0
  · rw [hp,zero,zero_mul,mul_zero,mul_zero]
  by_cases hq : Trio.number i B R (mate p) = 0
  · simp only [hq,zero,mul_zero]
  obtain ⟨x,y⟩ := shared i B R p (mate p) h (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
  unfold retained
  rw [x,y]
theorem exactMask :
    umean (Helpers i) (fun D => exactTerm T i D R p (mate p)) =
    umean (Helpers i) (fun D => exactCoin T i D R p) := by
  rw [fair i p]
  apply umean_congr
  intro D
  unfold exactCoin coin
  simp only [←nsmul_eq_mul]
  rw [←sum_powerset_apply_card (x:=contacts i p D)
    (fun n => exactFee T (joined i D R p) n ((contacts i p D).card-n))]
  congr 1
  apply sum_congr rfl
  intro E he
  obtain ⟨h1,h2⟩ := matchCounts i p D R E (mem_powerset.mp he)
  rw [termFee,h1,h2,fixedScore]
theorem exactAmount : amount i (fullSiblings T i) = amount i (allCoins T i) := by
  unfold amount fullSiblings allCoins
  simp_rw [umean_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [commute (fun b r => exactTerm T i b r x (mate x)),commute (fun b r => exactCoin T i b r x)]
  exact umean_congr fun r => exactMask T i r x
theorem partitionBill : fullBill T i B R = fullSiblings T i B R + fullEarlier T i B R := by
  unfold fullBill bill pairs
  simp only [fullSiblings,fullEarlier,exactTerm,Finset.sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  let a y := exactTerm T i B R x y
  change ∑ y ∈ univ.erase x, a y = a (mate x) + ∑ y, if frontKey 2 x = frontKey 2 y then 0 else a y
  let g y := if frontKey 2 x = frontKey 2 y then 0 else a y
  have e := sum_erase_add univ g (mem_univ x)
  have gx : g x = 0 := if_pos rfl
  rw [gx,add_zero] at e
  change _ = _ + ∑ y, g y
  rw [←e,←sum_erase_add _ a (mem_erase.mpr ⟨mateNE x,mem_univ _⟩ : mate x ∈ univ.erase x),
      ←sum_erase_add _ g (mem_erase.mpr ⟨mateNE x,mem_univ _⟩ : mate x ∈ univ.erase x)]
  have gm : g (mate x) = 0 := if_pos (mateKey x)
  rw [gm,add_zero,add_comm (a (mate x))]
  congr 1
  apply sum_congr rfl
  intro y hy
  have e := mem_erase.mp hy
  exact (if_neg (mt (groupTwo x y).mp (not_or.mpr ⟨e.1,(mem_erase.mp e.2).1⟩))).symm
theorem exactBooked : amount i (fullBill T i) = amount i (fullSiblings T i) + amount i (fullEarlier T i) := by
  unfold amount
  rw [←mul_add,←umean_add]
  congr 1
  apply umean_congr
  intro b
  rw [←umean_add]
  exact umean_congr fun r => partitionBill T i b r

theorem exactSplit :
    amount i (fullBill T i) = amount i (allCoins T i) + amount i (fullEarlier T i) := by
  rw [exactBooked,exactAmount]
#print axioms exactSplit
end
end Short2755.Primary.TrioCross
