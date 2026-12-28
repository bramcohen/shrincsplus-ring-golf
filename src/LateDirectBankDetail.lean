import LateDirectBankBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open Finset _root_.Uniform2754.LateProduct.Fast
open Reuse (arg arg_eq)
noncomputable section
set_option maxHeartbeats 2400000

/-- Only the opening with no new arrivals and the five short families need certificates. -/
def Certified (T : Bank.Table) :=
  Bank.column T 0 0 0 false = true ∧
  ∀ f, 1 ≤ f → f ≤ 5 → ∀ e l, e+l ≤ 10 → ∀ i, Bank.column T f e l i = true

def eligible (b k e l : ℕ) (i : Bool) :=
  decide ((b = 0 ∧ e+l = 0 ∧ k ≤ 28 ∧ i = false) ∨ (b ≠ 0 ∧ k+e+l ≤ 10))

theorem certified {T : Bank.Table} {u b k e l : ℕ} {i : Bool} (tests : Certified T)
    (hu : Width u) (h : eligible b k e l i = true) :
    ∀ o, check T (Bank.index u b) k e l i o (Direct.rate u b k e l i o) = true := by
  unfold eligible at h
  have he := of_decide_eq_true h
  refine column_ok hu ?_ ?_
  · rcases he with ⟨hz,he,hk,_⟩ | h
    · exact Or.inl ⟨hz,he,hk⟩
    exact Or.inr h
  rcases he with ⟨rfl,hz,_,rfl⟩ | ⟨hb,hk⟩
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
    exact tests.1
  exact tests.2 _ (by unfold Bank.index; split_ifs <;> omega)
    (by unfold Bank.index; split_ifs <;> omega) _ _ (by omega) _

def choose (T : Bank.Table) (u b k e l : ℕ) (i : Bool) (G : Gain) :=
  if eligible b k e l i then product T (Bank.index u b) k e l i G
  else Reuse.product u b k e l i G

def column (T : Bank.Table) (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) (e l : ℕ) :=
  let j := w.k+(e+l)
  let d := depth b age w j
  let v := shift n age w j 0 0 d
  arg w.k fun k => arg e fun r => arg l fun t => arg d fun p =>
  arg v.y fun y => arg v.z fun z => arg v.ty fun ty => arg v.tz fun tz =>
    choose T u b k r t i (Reuse.gain Q (k+(r+t)) p y z ty tz)

theorem column_le {T : Bank.Table} {u : ℕ} (tests : Certified T) (hu : Width u)
    (b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) (e l : ℕ) :
    dot u b w.k e l i (next n b Q age w (w.k+(e+l))) ≤ column T u b n Q i age w e l := by
  simp only [column, arg_eq, Reuse.gain_eq, choose]
  split
  · rename_i h
    exact product_le (next_same n b Q age w (w.k+(e+l))) (certified tests hu h)
  exact le_of_eq (Reuse.product_eq ..).symm

def detail (T : Bank.Table) (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :=
  triangle u b n w.k (rates u b n age w) (cut b n w.k) (column T u b n Q i age w)

theorem detail_le {T : Bank.Table} {u : ℕ} (tests : Certified T) (hu : Width u)
    (b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :
    Numeric.detail u b n Q i age w ≤ detail T u b n Q i age w := by
  simp only [Numeric.detail, detail, triangle, total_eq, times_eq, Packed.bump]
  refine sum_le_sum fun d _ => Nat.mul_le_mul_left _ (sum_le_sum fun e _ => ?_)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (column_le tests hu b n Q i age w e (d-e)))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
