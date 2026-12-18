import WordShift
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

abbrev Shifts (n : ℕ) := Fin n → Fin 54
abbrev Factor := ℕ → ℕ → ℚ

def productTerm (f : Factor) (n t : ℕ) (a : Shifts n) :=
  ∏ i, f (t+i.val) (a i).val
def clipped (n j : ℕ) (a : Shifts n) :=
  min 242 (j+∑ i, (a i).val)
def expansion (f : Factor) (g : Curve) (n t j : ℕ) :=
  ∑ a : Shifts n, productTerm f n t a * g (clipped n j a)

theorem baseSeries (f : Factor) (g : Curve) (t j : ℕ) (h : j ≤ 242) :
    expansion f g 0 t j=g j := by
  simp [expansion,productTerm,clipped,Shifts,min_eq_right h]

theorem consSeries (f : Factor) (g : Curve) (n t j : ℕ) :
    expansion f g (n+1) t j =
      ∑ d ∈ range 54, f t d * expansion f g n (t+1) (min 242 (j+d)) := by
  rw [expansion,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 54)),
    Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro d _
  rw [expansion,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [productTerm,clipped,Fin.consEquiv,Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero]
  have id (i : Fin n) : t+(i.val+1)=t+1+i.val := by omega
  simp_rw [id]
  rw [mul_assoc]
  have clip (k : ℕ) : min 242 (j+(d.val+k))=min 242 (min 242 (j+d.val)+k) := by omega
  rw [clip]

def slotAt (t : ℕ) : Index := ⟨code 16 t % 14,Nat.mod_lt _ (by decide)⟩

def order (t : ℕ) : ℕ → List Index
  | 0 => []
  | n+1 => slotAt t :: order (t+1) n

theorem orderAll : order 0 14 = slots := by decide +kernel

variable (i : Fin 31) (x : Phys) (B : Fin (load i) → Path)
def physicalFactor : Factor := fun t => shiftCost i x B (slotAt t)

theorem physicalSeries (g : Curve) (n t j : ℕ) (hj : j≤242) :
    rankDP i x B g (order t n) j = expansion (physicalFactor i x B) g n t j := by
  induction n generalizing t j with
  | zero => exact (baseSeries _ _ _ _ hj).symm
  | succ n ih =>
    rw [order,rankDP,shifted,consSeries]
    apply sum_congr rfl
    intro d _
    rw [ih _ _ (min_le_left _ _)]
    rfl

variable (q : ℕ) (seven : Bool) (w : Kernel) (l : Lane) (last : ℕ → Curve)
def boundFactor : Factor := fun t => stepFee q seven w t (lookup l t)

theorem chargeSeries (n t j : ℕ) (a : State) (hj : j≤242) (ht : n+t=14)
    (stop : n=0 → a.k=(l 13).output) :
    eval q seven w last l n t a j =
      expansion (boundFactor q seven w l) (last (l 13).output) n t j := by
  induction n generalizing t j a with
  | zero =>
    rw [baseSeries _ _ _ _ hj,eval,stop rfl]
  | succ n ih =>
    rw [eval,consSeries]
    apply sum_congr rfl
    intro d _
    rw [ih _ _ _ (min_le_left _ _) (by omega) (by
      intro h
      have u : t=13 := by omega
      rw [u]
      rfl)]
    rfl

#print axioms physicalSeries
#print axioms chargeSeries
end
end Short2755.Primary.Trio.Track.Block
