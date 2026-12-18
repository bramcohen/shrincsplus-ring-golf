import Uniform2754HighSourceOrbitFirstPricing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def licensed (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (g : ℤ) (s : Finset Spot) :=
  ∃ a : ↥s ↪ Fin n, ∀ z, Many.marker f p t g z.val.1 z.val.2 (a z)

theorem shrinkLicense {s b : Finset Spot} (c : licensed f p t g s) (d : b ⊆ s) :
    licensed f p t g b := by
  obtain ⟨a,m⟩ := c
  let link : ↥b ↪ ↥s := ⟨fun z => ⟨z.val,d z.property⟩,fun _ _ e => Subtype.ext (congrArg (fun w : ↥s => w.val) e)⟩
  exact ⟨link.trans a,fun z => m (link z)⟩

def delta (q : ℚ) (g : ℤ) (h : ℕ) (z : Spot) := q^(slotWeight g h z)-1
def factor (q : ℚ) (g : ℤ) (h : ℕ) (s : Finset Spot) :=
  ∏ z∈s,delta q g h z

theorem factorNN {q : ℚ} (hq : 1 ≤ q) (g : ℤ) (h : ℕ) (s : Finset Spot) :
    0 ≤ factor q g h s :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (one_le_pow₀ hq)

theorem multiplied (q : ℚ) (g : ℤ) (h : ℕ) (s : Finset Spot) :
    q^(∑ z∈s,slotWeight g h z) = ∑ b∈s.powerset,factor q g h b := by
  rw [←prod_pow_eq_pow_sum]
  have e (z : Spot) : q^(slotWeight g h z) = 1 + delta q g h z := by unfold delta;ring
  simp_rw [e]
  rw [prod_one_add]
  rfl

theorem expand {q : ℚ} (hq : 1 ≤ q) (surv : Survives f p t h g) :
    q^(need n t h g) ≤ ∑ b∈(slotsHere g h).powerset,
      factor q g h b * Masks.ind (licensed f p t g b) := by
  obtain ⟨s,sub,price,a⟩ := surv
  refine le_trans (pow_le_pow_right₀ hq price) ?_
  rw [multiplied]
  have mon : s.powerset ⊆ (slotsHere g h).powerset := by
    intro x hx
    exact mem_powerset.mpr ((mem_powerset.mp hx).trans sub)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg mon ?_)
  · apply sum_le_sum
    intro b hb
    have e := shrinkLicense (show licensed f p t g s from a) (mem_powerset.mp hb)
    simp [Masks.ind,e]
  intro s _ _
  exact mul_nonneg (factorNN hq _ _ _) (by unfold Masks.ind;split <;> norm_num)

theorem billExpand {q : ℚ} (hq : 1 ≤ q) (k : Fin 3) (P : Bucket n → Prop)
    (guard : ∀ b, P b → Survives f (Event.tapes k b) t h g) :
    q^(need n t h g)*probability P ≤
    ∑ s∈(slotsHere g h).powerset, factor q g h s *
      probability (fun b => P b ∧ licensed f (Event.tapes k b) t g s) := by
  unfold probability
  simp_rw [←avgTimes]
  have reorder {X Y : Type} [Fintype Y] (s : Finset X) (u : X → Y → ℚ) :
      (∑ x ∈ s,avg (u x)) = avg (fun y => ∑ x ∈ s,u x y) := by
    unfold avg;rw [sum_comm (s:=univ),sum_div]
  rw [reorder]
  apply avgMono
  intro b
  by_cases e : P b
  · simpa [Masks.ind,e] using expand hq (guard b e)
  simp [Masks.ind,e]
#print axioms billExpand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
