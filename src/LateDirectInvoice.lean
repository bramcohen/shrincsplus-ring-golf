import Uniform2754ChainLateProofSatInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def four (f : Fin 4 → ℕ) := (f 0 + f 1) + (f 2 + f 3)

theorem four_eq (f : Fin 4 → ℕ) : four f = ∑ c, f c := by
  simp [four, Fin.sum_univ_succ, add_assoc]

def eligible (age : ℕ) (w : Window) : Bool :=
  decide (age = 3 ∧ w.k ≤ 3 ∧ w.x ≤ 5 ∧ w.k+w.x+w.y+w.z ≤ 8)

def book (n : ℕ) (T : ℕ → Fin 4 → Sheet) (b : ℕ) : Page :=
  if 8 ≤ b then
    let pool := fun i k r => four (fun c => (T b c).other i k r)
    ⟨fun i age w =>
      let base := pool i w.k (w.x+w.y+w.z)
      if eligible age w then min base (four (fun c => (T b c).kept i w)) else base,
     fun i k => pool i k (n-k)⟩
  else zero

theorem book_ok (n : ℕ) (S T : ℕ → Fin 4 → Sheet)
    (fine : ∀ b, 8 ≤ b → b ≤ 10 → ∀ i (w : Window), w.k+w.x+w.y+w.z ≤ n →
      eligible 3 w = true → (∑ c, (S b c).kept i w) ≤ ∑ c, (T b c).kept i w)
    (pool : ∀ b, 8 ≤ b → b ≤ 10 → ∀ i k r, k+r ≤ n →
      (∑ c, (S b c).other i k r) ≤ ∑ c, (T b c).other i k r) :
    Invoices n S (book n T) := by
  intro b hb top
  simp only [book, if_pos hb, four_eq]
  constructor
  · intro i age w _ _ hw
    have base := pool b hb top i w.k (w.x+w.y+w.z) (by omega)
    by_cases h : eligible age w = true
    · rw [if_pos h]
      have ha : age = 3 := by
        unfold eligible at h
        exact (of_decide_eq_true h).1
      subst age
      rcases le_total (∑ c, (T b c).other i w.k (w.x+w.y+w.z)) (∑ c, (T b c).kept i w) with le|le
      · exact Or.inr ⟨_,le_rfl,by omega,by rw [min_eq_left le]; exact base⟩
      · exact Or.inl ⟨rfl,by rw [min_eq_right le]; exact fine b hb top i w hw h⟩
    rw [if_neg h]
    exact Or.inr ⟨_,le_rfl,by omega,base⟩
  intro i k hk
  exact pool b hb top i k (n-k) (by omega)

theorem book_exact (n : ℕ) (S : ℕ → Fin 4 → Sheet) : Invoices n S (book n S) :=
  book_ok n S S (fun _ _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
