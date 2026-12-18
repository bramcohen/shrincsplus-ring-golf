import Alias29FastRowsProof
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem mul_ok (x : ℤ) (y : ℕ) : FastRows.mulTerm x y = x*y := by
  unfold FastRows.mulTerm
  split <;> simp_all
theorem totalFast : FastRows.total = _root_.Alias29.Transform.total := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [FastRows.total,_root_.Alias29.Transform.total,ih]
theorem amountFast : FastRows.amountAt = amountAt := by
  funext b f x y z w
  rw [FastRows.amountAt,amountAt,capFast,cntFast]
  rfl
theorem diffFast : FastRows.quickDiff = quickDiff := by
  funext b f x y z w
  simp only [FastRows.quickDiff,quickDiff,amountFast]
  rfl
theorem multiFast : FastRows.multi = multi := by
  funext b f
  rw [FastRows.multi,multi,accFast]
  rfl
theorem value_ok (b s m k a c v : ℕ) (f : ℕ → ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.value b s m k a c v f = gridValue b f (productAt b v s m k a c) := by
  rw [← fast_eq]
  simp only [FastRows.value,fastGrid,fastProduct,capFast,totalFast,diffFast,mul_ok,central_ok,front_ok s m hs hm,back_ok s m hs hm]
theorem code_ok (b s m k a c : ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) :
    FastRows.code b s m k a c = code b s m k a c := by
  rw [FastRows.code,multiFast,value_ok _ _ _ _ _ _ _ _ hs hm]
  rfl
#print axioms code_ok
end Short2755.Primary.RootGame.Alias29.Paths
