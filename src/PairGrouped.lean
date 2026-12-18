import PairLeavesGuard
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem ranksQ (f : List ℕ → ℚ) :
    (∑ r : Rank, f (digitsOf 14 r.val)) = ((words 14).map f).sum := by
  change (∑ r : Fin 255, f (digitsOf 14 r.val)) = _
  rw [← List.sum_ofFn]
  have e : List.ofFn (fun r : Fin 255 => digitsOf 14 r.val) = words 14 := by
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact (words_length 14 (by decide)).symm
    intro n h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  rw [←e,List.map_ofFn]
  rfl

def weighted (f : List ℕ → ℚ) := (wr.map fun p => p.2 * f p.1).sum

theorem ranksWeighted (f : List ℕ → ℚ) :
    (∑ x : Rank, f (digitsOf 14 x.val)) = weighted f := by
  rw [ranksQ]
  unfold weighted
  change ((wr.flatMap fun p => List.replicate p.2 p.1).map f).sum = _
  induction wr with
  | nil => rfl
  | cons p ps ih => simp [List.map_replicate,List.sum_replicate,ih,nsmul_eq_mul]

theorem atoms (f : Atom → ℚ) :
    (∑ a, f a) = ∑ m : Mask, ∑ x : Rank, ∑ l : Fin 4, f ((l,x),m) := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

def row (f : ℕ → ℚ) (m n : Mask) (t u : List ℕ) :=
  let q := fun k => sign m * sign n * f (jointCount k m n t u)
  4*q 0 + 4*q 1 + 8*q 2

def groupedTotal (f : ℕ → ℚ) :=
  ∑ m : Mask, weighted fun t => ∑ n : Mask, weighted fun u => row f m n t u

theorem groupedSum (f : ℕ → ℚ) :
    (∑ a : Atom, ∑ b : Atom, weight a * weight b * f (countBoth a b)) =
    groupedTotal f := by
  rw [atoms]
  unfold groupedTotal
  apply sum_congr rfl
  intro m _
  rw [←ranksWeighted]
  apply sum_congr rfl
  intro x _
  simp_rw [atoms]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm,←ranksWeighted]
  apply sum_congr rfl
  intro y _
  unfold row
  apply Eq.trans _ (relations (fun k => sign m * sign n *
    f (jointCount k m n (digitsOf 14 x.val) (digitsOf 14 y.val))))
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  rw [reduced]
  rfl

#print axioms groupedSum
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
