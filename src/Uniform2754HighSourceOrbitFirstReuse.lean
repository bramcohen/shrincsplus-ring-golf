import Uniform2754HighSourceOrbitFirstExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
open scoped BigOperators
namespace Extra
variable {X Y : Type} [DecidableEq X]

def roll (p : ℚ) (r : Y → X → ℚ) : List Y → Finset X → ℚ
  | [],s => p^s.card
  | y::ys,s => roll p r ys s + ∑ x∈s,r y x * roll p r ys (s.erase x)

def total (d : X → ℚ) (f : Finset X → ℚ) (s : Finset X) :=
   ∑ b∈s.powerset,(∏ x∈b,d x) * f b

def base (p : ℚ) (d : X → ℚ) (s : Finset X) := ∏ x ∈ s, (1+p*d x)
def bonus (p : ℚ) (d : X → ℚ) (r : Y → X → ℚ) (s : Finset X) (y : Y) :=
   1 + ∑ x∈s, r y x * d x / (1+p*d x)

theorem leave (d : X → ℚ) (f : Finset X → ℚ) (s : Finset X) (x : X) (hx : x ∈ s) :
    (∑ b ∈ s.powerset, if x∈b then (∏ i∈b,d i) * f (b.erase x) else 0) =
      d x * total d f (s.erase x) := by
  conv_lhs => rw [←insert_erase hx,sum_powerset_insert (notMem_erase x s)]
  have e (b : Finset X) (hb : b ∈ (s.erase x).powerset) : x ∉ b :=
    fun m => notMem_erase x s (mem_powerset.mp hb m)
  rw [sum_eq_zero (fun b hb => if_neg (e b hb)),zero_add,total,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [if_pos (mem_insert_self ..),prod_insert (e b hb),erase_insert (e b hb),mul_assoc]

theorem step (d r : X → ℚ) (f : Finset X → ℚ) (s : Finset X) :
    total d (fun b => f b + ∑ x∈b,r x*f (b.erase x)) s =
      total d f s + ∑ x∈s,r x*d x*total d f (s.erase x) := by
  unfold total
  simp only [mul_add,sum_add_distrib]
  congr 1
  have lift (b : Finset X) (hb : b ∈ s.powerset) :
      (∏ i∈b,d i) * (∑ x∈b,r x*f (b.erase x)) =
      ∑ x∈s, r x * (if x∈b then (∏ i∈b,d i) * f (b.erase x) else 0) := by
    rw [mul_sum,←sum_subset (mem_powerset.mp hb) (f:=fun x =>
      r x * (if x∈b then (∏ i∈b,d i) * f (b.erase x) else 0)) (by intro x _ h;simp [h])]
    exact sum_congr rfl (fun x hx => by rw [if_pos hx,mul_left_comm])
  rw [sum_congr rfl lift,sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←mul_sum,leave d f s x hx,mul_assoc]
  rfl

theorem rollNN {p : ℚ} {r : Y → X → ℚ} (hp : 0 ≤ p) (hr : ∀ y x, 0 ≤ r y x) (ys : List Y)
    (s : Finset X) : 0 ≤ roll p r ys s := by
  induction ys generalizing s with
  | nil => rw [roll];positivity
  | cons y ys ih =>
    rw [roll]
    exact add_nonneg (ih _) (sum_nonneg fun _ _ => mul_nonneg (hr _ _) (ih _))
#print axioms step
end Extra
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
