import Uniform2754OrderedEligibility
import Alias29PinTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {a w : Path} {i j r b : ℕ} {x : ℤ}

def allowed (lag stop m r b : ℕ) : Prop :=
  (stop < r+4 → (if lag = 0 then 9-tag b else 7+lag) ≤ m) ∧
  (stop < r+8 → 5+lag-tag b ≤ m)

instance (lag stop m r b : ℕ) : Decidable (allowed lag stop m r b) := by
  unfold allowed
  infer_instance

def fee (lag stop m r b : ℕ) : ℚ :=
  if allowed lag stop m r b then (units lag stop r b : ℚ) / 2048 else 0

theorem fee_nn (lag stop m r b : ℕ) : 0 ≤ fee lag stop m r b := by
  unfold fee
  split <;> positivity

theorem rate_le {stop lag m : ℕ} (mark : markAt a w i j x)
    (legal : j+2 ≤ m) (short : m ≤ 10)
    (e : Released a w r b) (hr : r ≤ i+1) (hb : b ≤ 4)
    (date : stop = i+1+lag) (late : lag ≤ 3) :
    siteRate (i+1+j-r) ≤ fee lag stop m r b := by
  obtain ⟨p,q,u⟩ := eligible mark legal short e hr hb date late
  have h := age mark (by omega) e hr hb
  have z : tag b ≤ 2 := min_le_right _ _
  have d : minimumAge 4 ≤ i+1-r+j := by change 8 ≤ _;omega
  rw [show i+1+j-r=i+1-r+j by omega,fee,if_pos (show allowed lag stop m r b from ⟨p,q⟩)]
  refine (firstBound d le_rfl le_rfl).trans ?_
  rw [firstCharge,if_neg (not_lt.mpr d),max_eq_left d]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by norm_num)

theorem charge_pin {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {z : Site}
    {stop lag m : ℕ} (legal : j+2 ≤ m) (short : m ≤ 10)
    (hr : r ≤ i+1) (hb : b ≤ 4) (date : stop = i+1+lag) (late : lag ≤ 3)
    (endTime : i+1+j ≤ 44) (old : Sparse p blank S r M) (sub : T ⊆ S)
    (same : ∀ v ∈ T, (p v).site r = z)
    (rel : ∀ v ∈ T, Released (p v) w r b)
    (marks : ∀ v ∈ T, markAt (p v) w i j x) :
    Sparse p blank T (i+1+j) (M * fee lag stop m r b) := by
  rcases T.eq_empty_or_nonempty with h|⟨v,hv⟩
  · intro V subset _
    subst T
    have empty : V = ∅ := Finset.Subset.antisymm subset (Finset.empty_subset _)
    rw [empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg p old) (fee_nn ..)
  have hits : ∀ u ∈ T, (p u).site (i+1+j) = target (frame w i) j x := by
    intro u hu
    exact locate (marks u hu).2.2
  apply sparseMono p (pin old sub (by omega) endTime same hits) (Finset.Subset.refl _)
  exact mul_le_mul_of_nonneg_left
    (rate_le (marks v hv) legal short (rel v hv) hr hb date late) (sparseNonneg p old)

#print axioms charge_pin
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
