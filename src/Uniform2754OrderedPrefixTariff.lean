import Uniform2754OrderedConvolution
import Uniform2754OrderedMarkedSlice
namespace Uniform2754.OrderedAssign.Prefix
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

variable {I : Type} [DecidableEq I] {V : Finset I} {i : I}

open Short2755.Primary.RootGame.Alias29.Reentry
open Partial.Ordered Paired
variable [Fintype I]

def permitted (t lag m : ℕ) : Status → Prop
  | .pending => True
  | .centered => False
  | .released a l rad _ => allowed lag (t+lag) m (4*a+l+1) rad

def point (t lag : ℕ) : Status → ℚ
  | .pending => 1/2048
  | .centered => 0
  | .released a l rad paid => ((units lag (t+lag) (4*a+l+1) rad:ℚ) / 2048) / prepaid rad paid

theorem primary_eq (t lag m : ℕ) (s : Status) :
    sliceFee t lag m s = if permitted t lag m s then point t lag s else 0 := by
  split
  next h =>
    cases s <;> simp only [permitted] at h <;> simp [sliceFee,point,fee,h]
  next h =>
    cases s <;> simp only [permitted] at h <;> simp_all [sliceFee,fee]

def tariff (t lag m f : ℕ) (s : I → Status) :=
  let A := univ.filter fun a => permitted t lag m (s a)
  let W := point t lag ∘ s
  convolution (coeff W A) (coeff W Aᶜ) m f

theorem quote (t lag m f : ℕ) (s : I → Status) :
    (∑ u : Fin m ⊕ Fin f ↪ I,
      (∏ a, sliceFee t lag m (s (u (.inl a)))) * ∏ b, point t lag (s (u (.inr b)))) =
      tariff t lag m f s := by
  let A := univ.filter fun a => permitted t lag m (s a)
  let W := point t lag ∘ s
  have eq := combine (Fin m) (Fin f) W A Aᶜ disjoint_compl_right
  rw [Fintype.card_fin,Fintype.card_fin] at eq
  refine Eq.trans ?_ eq
  rw [eligible,splitPicks,union_compl, sum_filter]
  apply sum_congr rfl
  intro u _
  rw [Fintype.prod_sum_type]
  split
  next good =>
    refine congrArg (· * ∏ b, point t lag (s (u (.inr b)))) ?_
    exact prod_congr rfl fun a _ => by rw [primary_eq,if_pos (mem_filter.mp (good.1 a)).2];rfl
  next bad =>
    have ex : ∃ a, u (.inl a) ∉ A := by
      by_contra! h
      exact bad ⟨h,fun _ => mem_univ _⟩
    obtain ⟨a,ha⟩ := ex
    have h : ¬ permitted t lag m (s (u (.inl a))) :=
      fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [prod_eq_zero (mem_univ a) (by rw [primary_eq,if_neg h]),zero_mul]
#print axioms quote
end
end Uniform2754.OrderedAssign.Prefix
