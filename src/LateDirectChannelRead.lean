import LateDirectChannels
import LateDirectMiddle
import LateDirectTwinLow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast Finset
noncomputable section
set_option maxHeartbeats 2400000

variable {u b n d e C R B : ℕ}

theorem subtotal (T : Bank.Table) (f k d : ℕ) (Q : Page) (i : Bool) :
    Bank.Run.subtotal T f k d Q.pool i = merged T f k d i Q := by
  simp only [Bank.Run.subtotal,Bank.Run.slice_eq,total_eq_run,merged,times_eq,total_eq,
    sum_add_distrib]

def continuation (n b : ℕ) (Q : Page) (a : ℕ) (w : Window) (d : ℕ) :=
  let j := w.k+d
  let p := depth b a w j
  let v := shift n a w j 0 0 p
  Reuse.gain Q j p v.y v.z v.ty v.tz

theorem inner (T : Bank.Table) (h : C ≤ B) (hb : b ≠ 0) (u n : ℕ) (Q : Page) (a : ℕ)
    (w : Window) (hd : d < 6-w.k) (he : e ≤ d) :
    Twin C R B
      (Bank.Run.inner T B R (Bank.index u b) w.k (continuation n b Q a w) d e)
      (column T u b n Q false a w e (d-e))
      (column T u b n Q true a w e (d-e)) := by
  have ok (i : Bool) : eligible b w.k e (d-e) i = true := by
    unfold eligible
    exact decide_eq_true (Or.inr ⟨hb,by omega⟩)
  simp only [Bank.Run.inner,Bank.Run.arg_eq,Bank.Run.pair,product_eq_run,column,Reuse.arg_eq,
    choose,ok,if_true,Nat.add_sub_of_le he,continuation]
  exact start h R _ _

def fallback (n : ℕ) (Q : Page) (a : ℕ) (w : Window) (d : ℕ) :=
  Middle.reset Q (w.k+d) (Middle.count n a w (w.k+d))

theorem outer (T : Bank.Table) (h : C ≤ B) (f k d : ℕ) (Q : ℕ → Page) :
    Twin C R B (Bank.Run.outer T B R f k (fun r => (Q r).pool) d)
      (merged T f k d false (Q d)) (merged T f k d true (Q d)) := by
  simp only [Bank.Run.outer,Bank.Run.pair,subtotal]
  exact start h R _ _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
