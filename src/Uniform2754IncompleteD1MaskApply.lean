import Uniform2754IncompleteD1MaskBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

def moveRoutes (t : ℕ) (s : State) (h : ℕ) (v : Move) (ms : ℕ → Marks) (i : ℕ) :=
  maskRoutes (t%4) (min s.center 4) h v.check (ms i)

theorem openRoutes {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (s : State) (h : ℕ) (v : Move) (ms : ℕ → Marks)
    {n w b x : ℕ} (table : MaskLookup n (moveRoutes t s h v ms))
    (hw : 0 < w) (hb : b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w n b x = true)
    (cap : Scatter.weightSum table.count table.selectors * 2^b < 2^w)
    (dest : ℕ → Marks)
    (lookup : ∀ i < n, digit w i x ≠ 0 → ∀ m ∈ moveRoutes t s h v ms i,
      m.sort = dest (table.index m)) :
    (∑ i ∈ range n, (digit w i x : ℚ) * routedPay p r t f s h v (ms i)) =
      ∑ d ∈ range table.size, (digit w d (table.applyRow w x) : ℚ) *
        f (masked (target r t s {} v) (dest d)) := by
  refine table.payment hw hb src cap (maskPay p r t f (target r t s {} v))
    (fun d => f (masked (target r t s {} v) (dest d))) ?_
  intro i hi nz m hm
  simp [maskPay,op,lookup i hi nz m hm]

theorem closeRoutes {r : Row} {t : ℕ} (cl : closing r t = true)
    (p : Price) (f : State → ℚ) (s : State) (h : ℕ) (v : Move) (ms : ℕ → Marks)
    {n w b x : ℕ} (table : MaskLookup n (moveRoutes t s h v ms))
    (hw : 0 < w) (hb : b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w n b x = true)
    (cap : Scatter.weightSum table.count table.selectors * 2^b < 2^w)
    (rate : ℕ → ℕ)
    (lookup : ∀ i < n, digit w i x ≠ 0 → ∀ m ∈ moveRoutes t s h v ms i,
      p t (t == r.last) (m.active ++ m.retired) = rate (table.index m)) :
    (∑ i ∈ range n, (digit w i x : ℚ) * routedPay p r t f s h v (ms i)) =
      (↑(∑ d ∈ range table.size, digit w d (table.applyRow w x) * rate d : ℕ) : ℚ) /
        unit * f (masked (target r t s {} v) {}) := by
  let g := f (masked (target r t s {} v) {})
  have eq := table.payment hw hb src cap (maskPay p r t f (target r t s {} v))
    (fun d => (rate d : ℚ) / unit * g) (by
      intro i hi nz m hm
      simp [maskPay,cl,lookup i hi nz m hm,g])
  refine eq.trans ?_
  rw [Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro d _
  rw [Nat.cast_mul,mul_div_assoc,mul_assoc]

#print axioms openRoutes
#print axioms closeRoutes
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
