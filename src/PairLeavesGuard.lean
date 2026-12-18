import PairLink
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def relation (l r : Fin 4) : Fin 3 :=
  if l = r then 0 else if l.val/2 = r.val/2 then 1 else 2

def joinCounts (k : Fin 3) (a b c x y z : ℕ) :=
  if k = 0 then a*x+b*y+c*z+c*z
  else if k = 1 then a*y+b*x+c*z+c*z
  else a*z+b*z+c*x+c*y

def together (k : Fin 3) (m n : Mask) (t u h : List ℕ) :=
  joinCounts k (same m t h) (near m t h) (choose3 m false true true)
    (same n u h) (near n u h) (choose3 n false true true)

theorem leaves (l r : Fin 4) (x y v : Rank) (m n : Mask) :
    (∑ j : Fin 4, event m (l,x) (j,v) * event n (r,y) (j,v)) =
      together (relation l r) m n (digitsOf 14 x.val) (digitsOf 14 y.val) (digitsOf 14 v.val) := by
  rw [Fin.sum_univ_four]
  simp_rw [ev]
  unfold together joinCounts relation
  fin_cases l <;> fin_cases r <;> norm_num [Fin.ext_iff,Fin.val_ofNat] <;> ring

def jointCount (k : Fin 3) (m n : Mask) (t u : List ℕ) : ℕ :=
  (wr.map fun p => p.2 * together k m n t u p.1).sum

theorem reduced (l r : Fin 4) (x y : Rank) (m n : Mask) :
    countBoth ((l,x),m) ((r,y),n) =
      jointCount (relation l r) m n (digitsOf 14 x.val) (digitsOf 14 y.val) := by
  unfold countBoth active
  rw [Fintype.sum_prod_type,sum_comm]
  apply Eq.trans _ (rankWeight (together (relation l r) m n (digitsOf 14 x.val) (digitsOf 14 y.val)))
  exact sum_congr rfl fun v _ => leaves l r x y v m n

theorem relations (f : Fin 3 → ℚ) :
    (∑ l : Fin 4, ∑ r : Fin 4, f (relation l r)) = 4*f 0 + 4*f 1 + 8*f 2 := by
  simp only [Fin.sum_univ_four]
  norm_num [relation,Fin.ext_iff,Fin.val_ofNat]
  ring
#print axioms reduced
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
