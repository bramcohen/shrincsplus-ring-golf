import Alias29ContactsPairCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask)

abbrev FullEvidence := Σ x : Bits 4,
  Evidence (factoryGroup k n) u b (stencil b x) m

def whole (s : FullEvidence u b k n m) :=
  units (factoryGroup k n) u b (stencil b s.1) m (factoryPick k n) v d s.2
def indexOf (s : FullEvidence u b k n m) :=
  degreeOf (factoryGroup k n) u b (stencil b s.1) m s.2

def panelPower (X : ℕ) :=
  ∑ x : Bits 4, matrixPower u b (populationSize k n) k n m (stencil b x) v d X

theorem powerPanel (X : ℕ) :
    panelPower u b k n m v d X =
      (pack X (whole u b k n m v d) (indexOf u b k n m):ℚ) := by
  rw [pack,Fintype.sum_sigma,Nat.cast_sum,panelPower]
  apply sum_congr rfl
  intro x _
  rw [←factoryMatrix,powerEq];rfl

def ticketPrice (F : ℕ → ℚ) :=
  readPrice (populationSize k n) b (panelPower u b k n m v d) F /
    (radix b:ℚ)^populationSize k n / Fintype.card (Bits 4)

theorem ticketEq (F : ℕ → ℚ) :
    avg (fun x => normalizedPrice m (stencil b x) v d F (factoryGroup k n) u b (factoryPick k n)) =
      ticketPrice u b k n m v d F := by
  let W := whole u b k n m v d
  let D := indexOf u b k n m
  let R := pack 1 W D +1
  have bound (s : FullEvidence u b k n m) : D s < populationSize k n+1 := by
    have y := shortDegree (factoryGroup k n) u b (stencil b s.1) m s.2
    rw [(counts k n).1] at y;exact y
  have t := unpackWeighted R _ W D bound (Nat.lt_succ_self _) F
  rw [avg]
  simp only [normalizedPrice,integral,ticketPrice,readPrice,extractSum,powerPanel,
    Nat.floor_natCast,(counts k n).1]
  rw [←t,Fintype.sum_sigma]
  simp only [sum_div,W,D,whole,indexOf]
#print axioms ticketEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
