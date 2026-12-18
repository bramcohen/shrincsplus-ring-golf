import Uniform2754HighSourceOrbitFirstReuse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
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
