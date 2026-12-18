import Alias29ContactsPairRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9600
variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Pick (H : Type) := H → Option Bool
def band (g : Status) (r : Choice) : Option Bool :=
  if g.live ∨ r.shape=.dark then none else some (decide (2 ≤ r.shape.first))
def pickBand (g : H → Status) (r : H → Choice) : Pick H := fun j => band (g j) (r j)
def sideRate (g : Status) (u b : ℕ) : Option Bool → ℚ
  | none => 1
  | some d => if g.live then 0 else g.rate u b (if d then 2 else 0)
def basePrice (r : Choice) (t : Bool) : ℚ :=
  if r.shape=.dark then 1 else ((r.shape.atom 1).copies:ℚ) / 16 * prepaid r.radius t

theorem chooseBand (g : Status) (u b : ℕ) (t : Bool) (r : Choice) :
    cost g u b t r = sideRate g u b (band g r) * basePrice r t := by
  by_cases d : r.shape=.dark
  · simp [cost,basePrice,d,band,sideRate]
  by_cases v : g.live=true
  · cases g <;> simp [Status.live] at v
    simp [cost,basePrice,d,band,sideRate,Status.rate,Status.live]
  have e : g.rate u b (if decide (2≤r.shape.first) then 2 else 0)=g.rate u b r.shape.first := by
    cases g with
    | released a i n m =>
      by_cases y : 2≤r.shape.first
      · simp [Status.rate,enter,y,not_lt.mpr y]
      simp [Status.rate,enter,y,not_le.mp y]
    | _ => rfl
  simp only [cost,d,basePrice,band,v,Bool.false_eq_true,false_or,if_false,sideRate,e]
  ring

theorem rateNonneg (g : Status) (u b : ℕ) (d : Option Bool) : 0 ≤ sideRate g u b d := by
  cases d with
  | none => exact zero_le_one
  | some x => rw [sideRate];split;exact le_rfl;exact g.ratePos ..

def weight (g : H → Status) (u b : ℕ) (p : Pick H) := ∏ j, sideRate (g j) u b (p j)
def load (p : Pick H) (d : Bool) := (univ.filter fun j => p j=some d).card

variable {R : Type} [CommSemiring R] (ι : ℚ →+* R) (E L : R)
def token (d : Option Bool) : R :=
  (if d=some false then E else 1) * (if d=some true then L else 1)

theorem powers (p : Pick H) :
    (∏ j,token E L (p j)) = E^load p false * L^load p true := by
  unfold token load
  rw [prod_mul_distrib,←prod_filter,←prod_filter,prod_const,prod_const]

theorem polynomial (g : H → Status) (u b : ℕ) :
    (∑ p : Pick H, ι (weight g u b p) * (E^load p false * L^load p true)) =
      ∏ j, (1 + ι (sideRate (g j) u b (some false)) * E +
        ι (sideRate (g j) u b (some true)) * L) := by
  simp_rw [←powers E L,weight,map_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j d => ι (sideRate (g j) u b d) * token E L d)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,sideRate]
  ring
#print axioms chooseBand
#print axioms polynomial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
