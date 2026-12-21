import Uniform2754LatePrefixPairSum

/-! Pay the ordered pair totals from the inventory, even after
removal of the first helper from the second pool. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}

def pools (r : Row) (t : ℕ) (B : Finset (Fin n)) (d : Fin n → ℕ) :=
  pool (book (phase r t) B d) B

theorem pool_cross {i : Fin n} {a c : Bool} (mem : i ∈ pools r t B d a) :
    i ∈ pools r t B d c ↔ a = c := by
  cases a <;> cases c <;> simp [pools,pool] at mem ⊢ <;> tauto

theorem rest_size (h : Inventory r t s B d) {a : Bool} (c : Bool) {i : Fin n}
    (mem : i ∈ pools r t B d a) :
    ((pools r t B d c).erase i).card = restCount r s a c := by
  have size : (pools r t B d c).card = s.slots r c := pool_size h c
  unfold restCount
  by_cases e : a = c
  · rw [card_erase_of_mem ((pool_cross mem).mpr e),size,e]
    simp
  · rw [erase_eq_of_notMem (mt (pool_cross mem).mp e),size]
    rw [show (a == c) = false from beq_eq_false_iff_ne.mpr e]; rfl

theorem pool_total (h : Inventory r t s B d) (a : Bool) (date dist : ℕ) :
    ∑ i ∈ pools r t B d a, lanePoint r d date dist i ≤
      s.total r t a date dist (s.slots r a) := by
  rw [←pool_size h]
  exact pool_rates h (Subset.refl _) _ _

theorem pairs_bound (h : Inventory r t s B d) (m mode : ℕ) (a c : Bool)
    (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v) :
    ((pairs (pools r t B d) a c).map (Plan.cost r t s m mode d F)).sum ≤
      pairSum s (m+(mode == 2).toNat) (s.total r t a (t+1) 1024 (s.slots r a))
        (s.total r t c (t+1) 1023 (restCount r s a c)) a c F := by
  apply pair_pool _ _ _ _ _ _ _ _ _ _ nn _ _ (pool_total h a _ _)
  intro i mem
  rw [←rest_size h c mem]
  exact pool_rates h (erase_subset _ _) _ _

#print axioms pairs_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
