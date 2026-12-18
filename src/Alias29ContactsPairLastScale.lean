import Alias29ContactsPairReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 10800
variable (w : Window) (q : ℕ)

def guardUnit : Status → ℕ
  | .centered => 0
  | .pending => 1
  | .released a _ rad mark => guard (11-a) (premium rad mark)
def endUnit : Status → ℕ
  | .centered => 0
  | .pending => 1
  | .released a _ rad mark => enter (11-a) 0 (premium rad mark)

theorem endUnitEq (s : Status) : s.pairRate = (endUnit s:ℚ)/2048 := by
  cases s <;> norm_num [Status.pairRate,endUnit]
theorem guardUnitEq (s : Status) : s.guardRate = (guardUnit s:ℚ)/2048 := by
  cases s <;> norm_num [Status.guardRate,guardUnit]

theorem totalCast (f : Status → ℤ) :
    ((totalView w q f:ℤ):ℚ) = totalView w q (fun s => (f s:ℚ)) := by
  simp only [totalView,blockProduct,palette,Int.cast_mul,Int.cast_pow]

theorem totalDivide (h : validState w q) (f : Status → ℚ) (d : ℚ) :
    totalView w q (fun s => f s / d) = totalView w q f / d^q := by
  let u (n t : ℕ) := n-min t n+(min t n-(if t=2 then 1 else 0))+(if t=2 then 1 else 0)
  have eq (n t : ℕ) (a : within n t) : u n t=n := by unfold within at a;unfold u;split <;>omega
  have sz := h.2.2.2
  have e := eq w.y w.ty h.2.1
  have l := eq w.z w.tz h.2.2.1
  unfold u at e l
  simp only [totalView,blockProduct,palette,div_pow,div_mul_div_comm,←pow_add]
  congr 2
  omega

def massUnit (f : Status → ℕ) :=
  (totalView w q (fun s => Multiplicative.ofAdd (f s))).toAdd

theorem massUnitEq (f : Status → ℕ) (d : ℚ) :
    totalSum w q (fun s => (f s:ℚ)/d) = (massUnit w q f:ℚ)/d := by
  simp only [totalSum,totalView,blockProduct,palette,massUnit,toAdd_mul,
    toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    add_div,mul_div_assoc,Nat.cast_id]

def pairInteger : ℤ := (massUnit w q endUnit:ℤ)^2 - (massUnit w q (fun s => endUnit s^2):ℤ)
theorem factorInteger : lastFactor w q = (pairInteger w q:ℚ)/2048^2 := by
  unfold lastFactor
  rw [show Status.pairRate = (fun s => (endUnit s:ℚ)/2048) from funext endUnitEq]
  simp only [endUnitEq,div_pow,←Nat.cast_pow]
  rw [massUnitEq,massUnitEq,div_pow]
  simp only [pairInteger,Int.cast_sub,Int.cast_pow,Int.cast_natCast,sub_div]
#print axioms factorInteger
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
