import Uniform2754HighSourceOrbitFirstExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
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

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Extra
variable {X Y : Type} [DecidableEq X] {p : ℚ} {d : X → ℚ} {r : Y → X → ℚ}

def bumps (p : ℚ) (d : X → ℚ) (r : Y → X → ℚ) (s : Finset X) : List Y → ℚ
  | [] => 1
  | y::ys => bonus p d r s y * bumps p d r s ys

theorem eraseBase (hp : 0 ≤ p) (hd : ∀ x, 0 ≤ d x) (s : Finset X) (x : X) (hx : x ∈ s) :
    base p d (s.erase x) = base p d s / (1+p*d x) := by
  have pos : 0 < 1+p*d x := by have := hd x;positivity
  rw [eq_div_iff pos.ne']
  rw [mul_comm]
  exact mul_prod_erase _ (fun i => 1+p*d i) hx

theorem boosts (hp : 0 ≤ p) (hd : ∀ x, 0 ≤ d x) (hr : ∀ y x, 0 ≤ r y x)
    {a b : Finset X} (sub : a ⊆ b) (ys : List Y) :
    0 ≤ bumps p d r a ys ∧ bumps p d r a ys ≤ bumps p d r b ys := by
  induction ys with
  | nil => simp [bumps]
  | cons y ys ih =>
    have lo (x : X) : 0 ≤ r y x * d x / (1+p*d x) := by have := hd x;have := hr y x;positivity
    have u : 0 ≤ bonus p d r a y := add_nonneg zero_le_one (sum_nonneg fun x _ => lo x)
    have z : bonus p d r a y ≤ bonus p d r b y :=
      add_le_add_right (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => lo x)) _
    rw [bumps,bumps]
    exact ⟨mul_nonneg u ih.1,mul_le_mul z ih.2 ih.1 (u.trans z)⟩

theorem envelope (hp : 0 ≤ p) (hd : ∀ x, 0 ≤ d x) (hr : ∀ y x, 0 ≤ r y x)
    (ys : List Y) (s : Finset X) :
    total d (roll p r ys) s ≤ base p d s * bumps p d r s ys := by
  induction ys generalizing s with
  | nil =>
    rw [bumps,mul_one,base,prod_one_add,total]
    apply le_of_eq
    apply sum_congr rfl
    intro b _
    rw [roll,prod_mul_distrib,prod_const,mul_comm]
  | cons y ys ih =>
    have e : roll p r (y::ys) =
        fun b => roll p r ys b + ∑ x∈b,r y x * roll p r ys (b.erase x) :=
      funext fun _ => by rw [roll]
    rw [e,step,bumps,bonus,add_mul,one_mul,mul_add,sum_mul,mul_sum]
    refine add_le_add (ih _) (sum_le_sum ?_)
    intro x hx
    have non : 0 ≤ base p d (s.erase x) := prod_nonneg fun i _ => by have := hd i;positivity
    have z := (ih (s.erase x)).trans (mul_le_mul_of_nonneg_left
      (boosts hp hd hr (erase_subset x s) ys).2 non)
    refine le_trans (mul_le_mul_of_nonneg_left z (mul_nonneg (hr _ _) (hd x))) ?_
    rw [eraseBase hp hd s x hx]
    apply le_of_eq
    ring
#print axioms envelope
end Extra

theorem envelopeQuote {Y : Type} {q o c : ℚ} (hq : 1 ≤ q) (ho : 0 ≤ o) (hc : 0 ≤ c)
    {r : Y → Spot → ℚ} (hr : ∀ y x, 0 ≤ r y x) (ys : List Y)
    (k : Fin 3) (P : Bucket n → Prop)
    (guard : ∀ b, P b → Survives f (Event.tapes k b) t h g)
    (book : ∀ s ⊆ slotsHere g h,
       probability (fun b => P b ∧ licensed f (Event.tapes k b) t g s) ≤
       c * Extra.roll o r ys s) :
    q^(need n t h g) * probability P ≤
      c * (Extra.base o (delta q g h) (slotsHere g h) *
        Extra.bumps o (delta q g h) r (slotsHere g h) ys) := by
  refine le_trans (billExpand hq k P guard) ?_
  have hd (z : Spot) : 0 ≤ delta q g h z := sub_nonneg.mpr (one_le_pow₀ hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ho hd hr ys _) hc)
  rw [Extra.total,mul_sum]
  apply sum_le_sum
  intro s hs
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (book s (mem_powerset.mp hs)) (factorNN hq _ _ _)
#print axioms envelopeQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
