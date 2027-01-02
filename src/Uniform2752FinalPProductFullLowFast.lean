import Uniform2752FinalPProductFullLowDefs

/-!
Kernel-memoized multi-row checker for `Uniform2752FinalPProductFullLowShape*`:
forces `collapsed.2` (`IntTree`) once per range check instead of once per `(k, m)`
pair, and forces `scaleTreeCenter k depth kt it` once per `k` instead of `29 - k` times.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 64000

namespace Uniform2754.ChainDetailed.Product

def forceNatFL {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNatFL_eq {β : Type} (n : ℕ) (k : ℕ → β) : forceNatFL n k = k n := by
  cases n <;> rfl

def forceIntFL {β : Type} (z : ℤ) (k : ℤ → β) : β :=
  match z with
  | .ofNat n => forceNatFL n fun n' => k (.ofNat n')
  | .negSucc n => forceNatFL n fun n' => k (.negSucc n')

theorem forceIntFL_eq {β : Type} (z : ℤ) (k : ℤ → β) : forceIntFL z k = k z := by
  cases z <;> simp only [forceIntFL, forceNatFL_eq]

def forceIntTree {β : Type} : IntTree → (IntTree → β) → β
  | .zero, k => k .zero
  | .leaf v, k => forceIntFL v fun v' => k (.leaf v')
  | .node l r, k =>
    forceIntTree l fun l' =>
      forceIntTree r fun r' =>
        k (.node l' r')

theorem forceIntTree_eq {β : Type} :
    ∀ (t : IntTree) (k : IntTree → β), forceIntTree t k = k t
  | .zero, _ => rfl
  | .leaf v, k => by simp only [forceIntTree, forceIntFL_eq]
  | .node l r, k => by simp only [forceIntTree, forceIntTree_eq l, forceIntTree_eq r]

def checkCenterRow768Fast (depth : ℕ) (kt : KeyTree) (it : IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s k : ℕ) : Bool :=
  forceIntTree (scaleTreeCenter k depth kt it) fun itK =>
    (List.range (29 - k)).all fun m =>
      bounded768 (fl s k m) (k + m) &&
        (IntTree.eval (polyEntrant768 m) depth kt itK == (lift768 (fl s k m) (k + m) : ℤ))

theorem checkCenterRow768Fast_eq (depth : ℕ) (kt : KeyTree) (it : IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s k : ℕ) :
    checkCenterRow768Fast depth kt it fl s k = checkCenterRow768 depth kt it fl s k := by
  simp only [checkCenterRow768Fast, forceIntTree_eq, checkCenterRow768]

def rowsLoop (depth : ℕ) (kt : KeyTree) (it : IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => rowsLoop depth kt it fl s a n && checkCenterRow768Fast depth kt it fl s (a + n)

def RowsValid (depth : ℕ) (kt : KeyTree) (it : IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s a b : ℕ) : Prop :=
  ∀ k, a ≤ k → k < b → checkCenterRow768 depth kt it fl s k = true

theorem rowsLoop_valid {depth : ℕ} {kt : KeyTree} {it : IntTree}
    {fl : Uniform2754.Small.Packed.Low} {s a : ℕ} :
    ∀ {n : ℕ}, rowsLoop depth kt it fl s a n = true → RowsValid depth kt it fl s a (a + n)
  | 0, _ => fun _ hi hl => by omega
  | n + 1, h => by
    rw [rowsLoop, Bool.and_eq_true, checkCenterRow768Fast_eq] at h
    intro k hi hl
    by_cases hk : k = a + n
    · exact hk ▸ h.2
    · exact rowsLoop_valid h.1 k hi (by omega)

def checkRowsRangeFast (depth : ℕ) (kt : KeyTree) (collapsed : Bool × IntTree)
    (fl : Uniform2754.Small.Packed.Low) (s a n : ℕ) : Bool :=
  collapsed.1 &&
    forceIntTree collapsed.2 fun it =>
      rowsLoop depth kt it fl s a n

theorem checkRowsRangeFast_sound {depth : ℕ} {kt : KeyTree} {collapsed : Bool × IntTree}
    {fl : Uniform2754.Small.Packed.Low} {s a n : ℕ}
    (h : checkRowsRangeFast depth kt collapsed fl s a n = true) :
    collapsed.1 = true ∧ RowsValid depth kt collapsed.2 fl s a (a + n) := by
  unfold checkRowsRangeFast at h
  rw [forceIntTree_eq, Bool.and_eq_true] at h
  exact ⟨h.1, rowsLoop_valid h.2⟩

theorem RowsValid.next {depth : ℕ} {kt : KeyTree} {it : IntTree}
    {fl : Uniform2754.Small.Packed.Low} {s a b c : ℕ}
    (h1 : RowsValid depth kt it fl s a b) (h2 : RowsValid depth kt it fl s b c) :
    RowsValid depth kt it fl s a c := by
  intro k hi hl
  by_cases hk : k < b
  · exact h1 k hi hk
  · exact h2 k (by omega) hl

#print axioms checkRowsRangeFast_sound
#print axioms RowsValid.next

end Uniform2754.ChainDetailed.Product
