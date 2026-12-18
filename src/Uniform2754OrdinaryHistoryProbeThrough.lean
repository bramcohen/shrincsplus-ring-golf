import Uniform2754OrdinaryHistoryProbeDebt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Debt
variable {H : Type} (p : Tapes H) (w : Path) (j : ℕ)
def tick (t : ℕ) (good : Prop) (f : Pending → ℚ) (a : Pending) : ℚ :=
  Masks.ind (canAdvance p w j t good) * f (issue p w j t good a)
def through (t : ℕ) (L : List Prop) (f : Pending → ℚ) : Pending → ℚ :=
  match L with
  | [] => f
  | h::s => tick p w j t h (through (t+1) s f)

theorem stepRate (t : ℕ) (ht : t<46) (a : Pending) (good : Prop) (c : ℚ) :
    tick p w j t good (fun z => Masks.ind (paid p (t+1) z) * c) a =
    Masks.ind (paid p t a) * (Masks.ind (backed p w j t good) * c) := by
  have h := paidStep p w j t good ht a
  have r (x y : Prop) : Masks.ind x * Masks.ind y = Masks.ind (x ∧ y) := by
    by_cases u : x <;> by_cases v : y <;> simp [Masks.ind,u,v]
  rw [tick,←mul_assoc,r,←h,←r,mul_assoc]

theorem stepFun (t : ℕ) (ht : t<46) (good : Prop) (c : ℚ) :
    tick p w j t good (fun z => Masks.ind (paid p (t+1) z) * c) =
    (fun a => Masks.ind (paid p t a) * (Masks.ind (backed p w j t good) * c)) :=
  funext fun a => stepRate p w j t ht a good c

variable {n : ℕ} (k : Fin 3) (x : Roster n) (i : Fin 11) (m : Panel.Mask)
def directAt (d : Fin 4) :=
  Visited (Event.tapes k x.1) (slotTime i d+1) (Sibling (Event.path k x.2) (slotTime i d)) ∨ m d

def advance := through (Event.tapes k x.1) (Event.path k x.2) j (4*i.val)
  [directAt k x i m 0,directAt k x i m 1,directAt k x i m 2,directAt k x i m 3]

def validWord := ∀ d,backed (Event.tapes k x.1) (Event.path k x.2) j (slotTime i d) (directAt k x i m d)

theorem advancePrice (a : Pending) (c : ℚ) :
    advance j k x i m (fun z => Masks.ind (paid (Event.tapes k x.1) (4*i.val+4) z) * c) a =
    Masks.ind (paid (Event.tapes k x.1) (4*i.val) a) * (Masks.ind (validWord j k x i m) * c) := by
  have r (u v : Prop) : Masks.ind (u ∧ v) = Masks.ind u * Masks.ind v := by
    by_cases h : u <;> by_cases l : v <;> simp [Masks.ind,h,l]
  have e (g : Fin 4 → Prop) : (∀ d,g d) ↔ g 0 ∧ g 1 ∧ g 2 ∧ g 3 := by
    constructor
    · exact fun h => ⟨h _,h _,h _,h _⟩
    rintro ⟨b,l,o,t⟩ d
    fin_cases d <;> assumption
  rw [validWord,e,r,r,r]
  simp only [advance,through]
  rw [show 4*i.val+4=4*i.val+1+1+1+1 by omega]
  simp only [stepFun _ _ _ _ (by omega : 4*i.val+1+1+1<46),stepFun _ _ _ _ (by omega : 4*i.val+1+1<46),
    stepFun _ _ _ _ (by omega : 4*i.val+1<46),stepFun _ _ _ _ (by omega : 4*i.val<46),mul_assoc]
  rfl

#print axioms advancePrice
end Debt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
