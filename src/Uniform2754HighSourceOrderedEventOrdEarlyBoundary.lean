import Uniform2754HighSourceOrderedEventOrdEarlyTransfers

/-! Check the endpoints of each block separately, with index zero
at the first block and index n at the final block. -/
namespace Uniform2754.EarlyReplay.Scan

def before {n : ℕ} (σ : Fin n → State) (a : State) (i : Fin (n+1)) :=
  if h : i.val = 0 then a else σ ⟨i.val-1,by omega⟩

def after {n : ℕ} (σ : Fin n → State) (b : State) (i : Fin (n+1)) :=
  if h : i.val < n then σ ⟨i.val,h⟩ else b

theorem before_tail {n : ℕ} (σ : Fin (n+1) → State) (a : State) (i : Fin (n+1)) :
    before σ a i.succ = before (fun j : Fin n => σ j.succ) (σ 0) i := by
  rw [before,before,dif_neg (by simp)]
  split
  · congr 1
    ext
    simp_all
  congr 1
  ext
  simp
  omega

theorem after_tail {n : ℕ} (σ : Fin (n+1) → State) (b : State) (i : Fin (n+1)) :
    after σ b i.succ = after (fun j : Fin n => σ j.succ) b i := by
  simp only [after,Fin.val_succ,Nat.succ_lt_succ_iff]
  split <;> rfl

theorem fits_of {X : Type} (K : X → Matrix) {s : ℕ} {u : Env}
    (n : ℕ) (f : Fin (n+1) → X) (σ : Fin n → State) (a b : State)
    (xs : Fin (n+1) → Input)
    (h : ∀ i, Covers s u (xs i) (K (f i)) (before σ a i) (after σ b i)) :
    Fits K s u n f σ a b (List.ofFn xs) := by
  induction n generalizing a with
  | zero =>
    rw [List.ofFn_succ,List.ofFn_zero,Fits]
    simpa [before,after] using h 0
  | succ n ih =>
    rw [List.ofFn_succ,Fits]
    constructor
    · simpa [before,after] using h 0
    apply ih
    intro i
    simpa only [before_tail,after_tail] using h i.succ

#print axioms fits_of
end Uniform2754.EarlyReplay.Scan
