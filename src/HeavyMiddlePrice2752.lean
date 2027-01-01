import HeavyMiddleBracket2752
import HeavyMiddleBook2752

/-! RetainedContact §9. The two branches share the physical endpoint,
with their own fixed tariffs. At j ≥ 26 both branches are supported. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev State := Fin 34 × Fin 8

def initial (k : Fin 3) (q : ℕ) (i : State) : ℚ :=
  let u := 16 * 2^k.val
  if i.2 = 0 then ((q.choose i.1.val * (u-1)^(q-i.1.val) : ℕ) : ℚ) / ((u^q : ℕ) : ℚ)
  else 0

def start (k : Fin 3) (q : ℕ) : Vec State × Vec State := (initial k q,0)

theorem start_nn (k : Fin 3) (q : ℕ) : 0 ≤ start k q := by
  refine ⟨?_,le_rfl⟩
  intro i
  change 0 ≤ initial k q i
  unfold initial
  dsimp only
  split
  · positivity
  · exact le_rfl

variable {L : Type} [Fintype L]

structure Schedule (L : Type) where
  stages : Fin 11 → Stage State L
  good : ∀ i l, Good (stages i l).action
  guard : Bool → Fin 34 → ℚ

def terminal (s : Schedule L) : Vec State × Vec State :=
  (fun i => s.guard (decide (4 ≤ i.2.val)) i.1,0)

def exactBill (s : Schedule L) (k : Fin 3) (q : ℕ) (b : Bool) (e : ℕ) :=
  ∑ f ∈ univ.filter (fun f => MiddleBand.bracket (endpoints false b) (maximum s.stages f) e),
    path s.stages (start k q) (terminal s) f

def upperBill (s : Schedule L) (k : Fin 3) (q : ℕ) (b : Bool) (e : ℕ) :=
  difference s.stages (start k q) (terminal s) (endpoints false b) e

theorem upper (s : Schedule L) (k : Fin 3) (q : ℕ) (b : Bool) (e : ℕ) :
    exactBill s k q b e ≤ upperBill s k q b e :=
  exact_bracket s.stages _ _ (start_nn k q) s.good _ _

abbrev Plans (L : Type) := Fin 3 → ℕ → Bool → ℕ → ℕ → Bool → Schedule L

def ticks (P : Plans L) : Tariff := fun k q b e =>
  W k q * ∑ j ∈ Ico 26 36, ∑ a : Bool, upperBill (P k q b e j a) k q b e

def Covers (P : Plans L) : Prop :=
  ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    let q := i+1
    let b := extra k q
    ∀ e ∈ endpoints false b, ∀ j ∈ Ico 26 36,
      prob q (fun a r => deepAt j k q a r ∧ atPeak k false b e a r) ≤
        ∑ a : Bool, exactBill (P k q b e j a) k q b e

theorem middle_of_plans (P : Plans L) (cover : Covers P) (budget : Bounds (ticks P)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) := by
  apply middle_of_change (change_bound budget)
  apply MiddleBook.retained (P:=ticks P)
  intro k i hi hl hq e he
  unfold ticks
  apply mul_le_mul_of_nonneg_left _ (W_nonneg k (i+1))
  exact sum_le_sum fun j hj => (cover k i hi hl hq e he j hj).trans
    (sum_le_sum fun _ _ => upper _ _ _ _ _)

#print axioms start_nn
#print axioms upper
#print axioms middle_of_plans
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
