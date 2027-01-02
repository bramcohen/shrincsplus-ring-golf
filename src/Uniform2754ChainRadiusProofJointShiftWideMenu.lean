import Uniform2754ChainRadiusProofJointShiftMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal
def weight (C u k : ℕ) (L : Bool → ℕ) (n b c s : ℕ) (l m : Mask) :=
  if c≤C then eligibleWeight u k L n b c s l m else
    let f := l.card
    if s+b+f ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
      (if l.Nonempty then 1 else 4) * (fullCoeff u 7 k L l true s + fullCoeff u 7 k L l false s)
    else 0

theorem weightBound (C u k : ℕ) (L : Bool → ℕ) (n b c s : ℕ) (l m : Mask)
    (hs : s<populationSize k L+1) :
    eligibleWeight u k L n b c s l m ≤ weight C u k L n b c s l m := by
  unfold weight
  split
  · exact le_rfl
  simp only [eligibleWeight,basisWeight]
  split
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add (unitLe _ _ _ _ _ _ _ _ hs)
      (unitLe _ _ _ _ _ _ _ _ hs))
  exact le_rfl

theorem monotone (b A : ℕ) (freq : Code → ℕ) (F G : OwnerFee)
    (h : ∀ p t a D k,F p t a D k ≤ G p t a D k) :
    ownerPrice b A freq F ≤ ownerPrice b A freq G := by
  unfold ownerPrice
  refine sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun D _ => sum_le_sum fun k _ =>
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _ _ _ _))
      (Nat.mul_le_mul_left _ (h _ _ _ _ _)))

def price (C R u k : ℕ) (L : Bool → ℕ) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (c : ℕ) (freq : Code → ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun z => z.2.2.2)
  ∑ s ∈ range (populationSize k L+1), ownerPrice b A freq (fun p t a D j =>
    ∑ m ∈ Paired.Duty.selected d inc fst,
      let l := Partial.due inc d m
      weight C u k L n b c s l m * chosenFees R n d m l.card b s A p t a D j)

theorem covers (C R u k : ℕ) (L : Bool → ℕ) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (c : ℕ) (freq : Code → ℕ) :
    LatePair.Joint.pooled R u k L n d inc fst c freq ≤ price C R u k L n d inc fst c freq := by
  unfold LatePair.Joint.pooled price
  dsimp only
  exact sum_le_sum fun s hs => monotone _ _ _ _ _ fun p t a D j =>
    sum_le_sum fun m _ => Nat.mul_le_mul_right _ (weightBound C u k L _ _ _ _ _ _ (mem_range.mp hs))
#print axioms covers
end WideFinal
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal

def entry (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) (a : Flags) :=
  price C R (Event.width i) w.k (fun t => if t then L else E) n d inc fst (E+L)
    (upperProfile n d w E L a)

def tariff (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :=
  ((univ : Finset Flags).filter (billFlag n d w E L)).sup (entry C R i n d inc fst w E L)

def invoice (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) :=
  ∑ j ∈ range ((n+1)^2), rowWeight n (Event.width i) w j *
    tariff C R i n d inc fst w (j%(n+1)) (j/(n+1))

theorem menuBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Window) (E L : ℕ) :
    menuInteger R i n d inc fst w E L ≤ tariff C R i n d inc fst w E L := by
  unfold menuInteger tariff
  refine Finset.sup_le fun a ha => le_trans ?_ (Finset.le_sup ha)
  exact covers C R (Event.width i) w.k (fun t => if t then L else E) n d inc fst (E+L)
    (upperProfile n d w E L a)

theorem rowBound (C R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4)
    (inc fst : Bool) (w : Window) :
    rowPrice R i n d inc fst w ≤ invoice C R i n d inc fst w := by
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (menuBound C R i n d inc fst w _ _)

#print axioms rowBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
