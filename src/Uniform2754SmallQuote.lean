import Uniform2754SmallGroup
namespace Uniform2754.Small
open Finset Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
noncomputable section
set_option maxHeartbeats 2200000

/-- Group.total includes the W singleton. Its correction may have either sign.
P is the retained local price including the fresh multiplier. Z is the padded
price, zero for detailed entries. Neither table depends on the W input count. -/
def quote (n h N : ℕ) (r d : ℚ) (P : ℕ → ℕ → ℚ) (Z : ℕ → ℚ) :=
  row n h N r 2 4 0 d Z P (fun l => (h.choose l:ℚ))

theorem quote_convex {n h N : ℕ} {r d : ℚ} {P : ℕ → ℕ → ℚ} {Z : ℕ → ℚ}
    (fit : h+n ≤ N) (hr : 0 ≤ r) (oz : ∀ i, 0 ≤ Z i) (op : ∀ l i, 0 ≤ P l i) :
    ConvexRow (quote n h N r d P Z) n :=
  row_convex fit hr (by norm_num) (by norm_num) oz op (by intro; positivity)

theorem price_bound (u b n w h N : ℕ) (R : Rows) (P : ℕ → ℕ → ℚ)
    (Z : ℕ → ℚ) (d : ℚ)
    (fit : n+w+h ≤ N) (hr : 0 ≤ rFee u b) (oz : ∀ i, 0 ≤ Z i)
    (cost : ∀ l ≤ h, ∀ t ≤ n+w, localPrice R l t ≤ P l t + 4^l * Z (t+l))
    (single : delta R ≤ d) :
    diagonal n w h (estimate u b R) ≤ quote (n+w) h N (rFee u b) d P Z w := by
  rw [← diagonalEq, estimate_eq, grouped_add, exception]
  let r := rFee u b
  let high := fun a q l : ℕ => r^a * 2^q * 4^l * Z (a+q+l)
  have hbound : grouped n w h (basic r (localPrice R)) ≤
      grouped n w h (fun a q l => basic r P a q l + high a q l) := by
    apply grouped_mono
    intro a ha q hq l hl
    have rr : 0 ≤ r := hr
    have k := mul_le_mul_of_nonneg_left (cost l hl (a+q) (by omega))
      (show 0 ≤ r^a * 2^q by positivity)
    unfold basic high
    simpa only [mul_add, mul_assoc] using k
  rw [grouped_add,basic_eq n w h r P] at hbound
  have hov : grouped n w h high ≤ selected r 4 N (h+w) Z := by
    have e := overflow (n:=n) (w:=w) (h:=h) (N:=N) fit hr
      (s:=2) (t:=4) (peak:=4) (by norm_num) (by norm_num) (by norm_num) le_rfl oz
    rw [triple_eq] at e
    exact e
  have single' := mul_le_mul_of_nonneg_left single (Nat.cast_nonneg (α:=ℚ) w)
  unfold quote row
  dsimp only [r] at *
  linarith only [single',hov,hbound]

theorem endpoints_paid (u b n w h N m : ℕ) (R : Rows) (P : ℕ → ℕ → ℚ)
    (Z : ℕ → ℚ) (d lo hi : ℚ)
    (fit : n+w+h ≤ N) (hr : 0 ≤ rFee u b) (oz : ∀ i, 0 ≤ Z i)
    (op : ∀ l i, 0 ≤ P l i)
    (cost : ∀ l ≤ h, ∀ t ≤ n+w, localPrice R l t ≤ P l t + 4^l * Z (t+l))
    (single : delta R ≤ d) (hw : w ≤ m) (hm : m ≤ n+w)
    (left : quote (n+w) h N (rFee u b) d P Z 0 ≤ lo)
    (right : quote (n+w) h N (rFee u b) d P Z m ≤ hi) :
    diagonal n w h (estimate u b R) ≤ blend m w lo hi :=
  (price_bound u b n w h N R P Z d fit hr oz cost single).trans
    (blend_chord (quote_convex (by omega) hr oz op) hw hm left right)

#print axioms endpoints_paid
end
end Uniform2754.Small
