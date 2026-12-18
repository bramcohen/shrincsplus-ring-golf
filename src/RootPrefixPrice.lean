import RootPrefixMoments
import RootIndividual
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (j k : Fin 512)

def occupancy (j : Fin 512) := count i (affix B 0) j
theorem stable : count i (affix B R) j = occupancy i B j := by
  unfold occupancy count Active
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  have e : home i (affix B R n) = home i (affix B 0 n) :=
    Fin.ext (congrArg (fun x : ℕ => x%512)
      (sameRoot (16*2^layer i) (B n) (fun s => R s n) 0 14))
  rw [e]

def G (j : Fin 512) := law (occupancy i B j) id
def GG (j k : Fin 512) :=
  if j = k then law (occupancy i B j) (fun x => x*x) else G i B j * G i B k

def F := fundsAt (split i) (affix B R)
theorem marginal :
    umean (split i).A (F i B R j) = preMass i (affix B R) j * G i B j := by
  rw [show umean (split i).A (F i B R j) = _ from singleOwner i (affix B R) j id]
  rw [stable]
  unfold G law
  exact umean_mul_left _ _

theorem cross :
    umean (split i).A (fun a => F i B R j a * F i B R k a) =
    (preMass i (affix B R) j * preMass i (affix B R) k) * GG i B j k := by
  unfold GG
  by_cases h : j=k
  · subst k
    rw [if_pos rfl]
    unfold F
    rw [singleOwner i (affix B R) j (fun x => x*x),stable]
    unfold law
    simp only [mul_mul_mul_comm (preMass i (affix B R) j) _ (preMass i (affix B R) j),
      umean_mul_left]
  · rw [if_neg h]
    have t : umean (split i).A (fun a => F i B R j a * F i B R k a) =
        umean (split i).A (F i B R j) * umean (split i).A (F i B R k) :=
      Terminal.joint i (affix B R) j k h id id
    rw [t,marginal,marginal,mul_mul_mul_comm]

abbrev Draw (i : Fin 31) := Matrix (load i) × (split i).A
def observed (x : Draw i) := obs i ((split i).unpack.symm (affix B x.1,x.2))
def mass := ∑ j, first i B j * G i B j
def square := ∑ j, ∑ k, pair i B j k * GG i B j k

theorem decompose (x : Draw i) : observed i B x = ∑ j, F i B x.1 j x.2 :=
  (partition i _).symm

theorem routeMean : umean (Draw i) (observed i B) = mass i B := by
  rw [umean_prod]
  simp_rw [decompose,umean_sum,marginal,umean_mul_right,linear]
  rfl

theorem routeSquare :
    umean (Draw i) (fun x => (observed i B x)^2) = square i B := by
  rw [umean_prod]
  simp_rw [decompose,pow_two,sum_mul,mul_sum,umean_sum,cross,umean_mul_right,quadratic]
  rfl

def bill := RootIndividual.best (mass i B) (square i B)
theorem localPrice : umean (Draw i) (fun x => price (observed i B x)) ≤ bill i B :=
  RootIndividual.moment (observed i B) (fun _ => umean_nonneg (RootPrice.nn _ _))
    (routeMean i B).le (routeSquare i B).le

theorem byRoute (g : ℚ → ℚ) :
    umean (Hist i) (fun H => g (obs i H)) =
      umean (Fin (load i) → Path) (fun v => umean (Draw i) (fun x => g (observed i v x))) := by
  rw [←umean_equiv (split i).unpack.symm,umean_prod]
  change umean (Fin (load i) → Front) (fun a => umean (split i).A (fun b => g (obs i ((split i).unpack.symm (a,b))))) = _
  rw [splitRows i]
  apply umean_congr
  intro v
  rw [umean_prod]
  rfl

theorem activeMean (w : Row) :
    total w id = ∑ t, Cells.weight w t * umean (Fin (load t) → Path) (mass t) := by
  apply sum_congr rfl
  intro t _
  rw [byRoute]
  exact congrArg (fun x => Cells.weight w t * x) (umean_congr (fun v => routeMean t v))

theorem activePrice (w : Row) :
    total w price ≤ ∑ t, Cells.weight w t * umean (Fin (load t) → Path) (bill t) := by
  apply sum_le_sum
  intro t _
  rw [byRoute]
  exact mul_le_mul_of_nonneg_left (umean_mono (fun v => localPrice t v)) (Cells.nonneg w t)
#print axioms activeMean
#print axioms activePrice
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
