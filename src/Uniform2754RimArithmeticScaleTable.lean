import Uniform2754RimArithmeticScaleCenter
import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleOther
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
section
def nearRows : List ℕ := eval% (guardRanks.map fun g => side g .near)
theorem nearRows_eq : (guardRanks.map fun g => side g .near) = nearRows := by decide +kernel
#print axioms nearRows_eq
def farRows : List ℕ := eval% (guardRanks.map fun g => side g .far)
theorem farRows_eq : (guardRanks.map fun g => side g .far) = farRows := by decide +kernel
#print axioms farRows_eq
def targetRows : List ℕ := eval% (guardRanks.map fun g => side g .target)
theorem targetRows_eq : (guardRanks.map fun g => side g .target) = targetRows := by decide +kernel
#print axioms targetRows_eq
def siblingRows : List ℕ := eval% (guardRanks.map fun g => side g .sibling)
theorem siblingRows_eq : (guardRanks.map fun g => side g .sibling) = siblingRows := by decide +kernel
#print axioms siblingRows_eq
end

abbrev Info := (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ

def info (g : GuardRank) : Info :=
  ((g.w,packed g),side g .near,side g .far,side g .target,side g .sibling)

def table : List Info := centerRows.zip (nearRows.zip (farRows.zip (targetRows.zip siblingRows)))

set_option maxHeartbeats 150000
private theorem join_tables {α : Type} (L : List α)
    (f : α → ℕ × ℕ) (a b c d : α → ℕ) (C : List (ℕ × ℕ)) (N F T S : List ℕ)
    (eC : L.map f = C) (eN : L.map a = N) (eF : L.map b = F)
    (eT : L.map c = T) (eS : L.map d = S) :
    (L.map fun g => (f g,a g,b g,c g,d g)) = C.zip (N.zip (F.zip (T.zip S))) := by
  subst C N F T S
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [List.map_cons, List.zip_cons_cons, ih]

theorem sideTable :
    (guardRanks.map fun g => ((g.w,packed g),side g .near,side g .far,side g .target,side g .sibling)) =
    centerRows.zip (nearRows.zip (farRows.zip (targetRows.zip siblingRows))) :=
  join_tables guardRanks (fun g => (g.w,packed g)) (fun g => side g .near)
    (fun g => side g .far) (fun g => side g .target) (fun g => side g .sibling)
    centerRows nearRows farRows targetRows siblingRows
    centerRows_eq nearRows_eq farRows_eq targetRows_eq siblingRows_eq

def getSide (z : Info) : Kind → ℕ
  | .near => z.2.1
  | .far => z.2.2.1
  | .target => z.2.2.2.1
  | .sibling => z.2.2.2.2

theorem getSide_eq (x : ℕ × ℕ) (f : Kind → ℕ) (k : Kind) :
    getSide (x,f .near,f .far,f .target,f .sibling) k = f k := by
  cases k <;> rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
