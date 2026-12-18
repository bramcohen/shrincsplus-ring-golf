import Uniform2754SmallQuote
namespace Uniform2754.ChainCompact.Mix
open Finset Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Four times the upper price for one H activation. Nat subtraction can
only increase the result relative to taking signed differences. -/
def spike (p1 p2 p5 p6 : ℕ) :=
  max (max (8*p1-(p5+p6)) (8*p2-p6)) (max (4*p5+2*p6) (4*p6))

theorem spike_bound (p1 p2 p5 p6 : ℕ) (a b c d : ℚ)
    (r1 : p1 = 2*a+b+c+d) (r2 : p2 = 2*b+c+d)
    (r5 : p5 = 4*c) (r6 : p6 = 4*d) :
    max (max (4*a+2*b+c+d) (4*b+2*c+d)) (max (4*c+2*d) (4*d)) ≤
    (spike p1 p2 p5 p6 : ℚ)/4 := by
  have h1 : (8:ℚ)*p1 ≤ spike p1 p2 p5 p6 + (p5:ℚ) + p6 := by
    exact_mod_cast (show 8*p1 ≤ spike p1 p2 p5 p6 + p5 + p6 by unfold spike; omega)
  have h2 : (8:ℚ)*p2 ≤ spike p1 p2 p5 p6 + (p6:ℚ) := by
    exact_mod_cast (show 8*p2 ≤ spike p1 p2 p5 p6 + p6 by unfold spike; omega)
  have h5 : (4:ℚ)*p5+2*p6 ≤ spike p1 p2 p5 p6 := by
    exact_mod_cast (show 4*p5+2*p6 ≤ spike p1 p2 p5 p6 by unfold spike; omega)
  have h6 : (4:ℚ)*p6 ≤ spike p1 p2 p5 p6 := by
    exact_mod_cast (show 4*p6 ≤ spike p1 p2 p5 p6 by unfold spike; omega)
  simp only [max_le_iff]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Specialize to four free, one W and one H. The singleton W is charged
separately, leaving coefficient 4 for t=1,l=0. -/
def bill (P : ℕ → ℕ → ℕ) (W : ℕ) :=
  P 0 0 + 4*P 0 1 + 14*P 0 2 + 16*P 0 3 + 9*P 0 4 + 2*P 0 5 +
  P 1 0 + 6*P 1 1 + 14*P 1 2 + 16*P 1 3 + 9*P 1 4 + 2*P 1 5 + W
def unitPrice (D : ℕ) (P : ℕ → ℕ → ℕ) (l t : ℕ) : ℚ := P l t / (D:ℚ)
def single (D : ℕ) (P : ℕ → ℕ → ℕ) (W : ℕ) := (W:ℚ)/D - 2*unitPrice D P 0 1

theorem selectFive (f : ℕ → ℚ) :
    selected 1 2 5 1 f = f 0 + 6*f 1 + 14*f 2 + 16*f 3 + 9*f 4 + 2*f 5 := by
  norm_num [Uniform2754.Small.selected,Finset.sum_range_succ,coeff,Nat.choose]
  ring

theorem quoted (D : ℕ) (P : ℕ → ℕ → ℕ) (W : ℕ) :
    quote 5 1 6 1 (single D P W) (unitPrice D P) (fun _ => 0) 1 =
      (bill P W : ℚ)/D := by
  have hz : selected 1 4 6 (1+1) (fun _ => 0) = 0 := by simp [Uniform2754.Small.selected]
  unfold quote row
  rw [hz,sum_range_succ,sum_range_succ,sum_range_zero,selectFive,selectFive]
  norm_num [single,unitPrice,bill]
  ring

theorem from_bill (u b D W : ℕ) (P : ℕ → ℕ → ℕ) (R : Rows)
    (hr : rFee u b = 1)
    (cost : ∀ l ≤ 1, ∀ t ≤ 5, localPrice R l t ≤ unitPrice D P l t)
    (sw : delta R ≤ single D P W) :
    diagonal 4 1 1 (estimate u b R) ≤ (bill P W : ℚ)/D := by
  have c : ∀ l ≤ 1, ∀ t ≤ 4+1, localPrice R l t ≤ unitPrice D P l t + 4^l * 0 :=
    fun l hl t ht => by simpa using cost l hl t ht
  have z := price_bound u b 4 1 1 6 R (unitPrice D P) (fun _ => 0) (single D P W)
    (by decide) (by rw [hr];norm_num) (fun _ => le_rfl) c sw
  rw [hr] at z
  exact z.trans_eq (quoted D P W)

#print axioms spike_bound
#print axioms from_bill
end Uniform2754.ChainCompact.Mix
