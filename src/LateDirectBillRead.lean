import LateDirectBillLookup
import LateDirectGridRead
import LateDirectInvoice
import LateDirectPageOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 16000

variable {A : Run.Charges} {K : Run.Directory} {M : Run.Map} {n b : ℕ}
  {F : Bool → ℕ → ℕ → ℕ} {G : Bool → Run.State → ℕ}

theorem charges (S : ℕ → Fin 4 → Sheet)
    (other : ∀ i k r, k+r ≤ n → four (fun c => (S b c).other i k r) ≤ F i k r)
    (kept : ∀ i (w : Window), w.k+w.x+w.y+w.z ≤ n → Numeric.eligible 3 w = true →
      four (fun c => (S b c).kept i w) ≤ G i (pack w))
    (pool_ok : A.pooledTest n F = true) (fine_ok : A.detailTest K M n G = true) :
    PageBelow n (Numeric.book n S b) (page (A.book K M b n)) := by
  by_cases hb : 8 ≤ b
  · simp only [Numeric.book,Run.Charges.book,if_pos hb,page]
    have p (i : Bool) (k r : ℕ) (h : k+r ≤ n) :=
      (other i k r h).trans (pooled_test pool_ok i k r h)
    constructor
    · intro i age w hw
      have base := p i w.k (w.x+w.y+w.z) (by omega)
      have same : Run.Charges.eligible age (pack w) = Numeric.eligible age w := rfl
      simp only [same]
      by_cases active : Numeric.eligible age w = true
      · simp only [if_pos active]
        have ag : age = 3 := (of_decide_eq_true active).1
        subst age
        exact bounded_min (A.access K M b n i (pack w)) base (fun v eq =>
          (kept i w hw active).trans (detail_test fine_ok i (pack w) v eq))
      simp only [if_neg active]
      exact base
    intro i k hk
    exact p i k (n-k) (by omega)
  simp only [Numeric.book,Run.Charges.book,if_neg hb]
  exact ⟨fun _ _ _ _ => le_rfl,fun _ _ _ => le_rfl⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
