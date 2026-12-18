import RootGuardCertTables
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def fails (g h : Guard) (d : ℕ) : Bool := if test g h d then false else true
def event (m : Mask) (g h : Guard) := choose3 m (fails g h 0) (fails g h 1) (fails g h 2)

def same (m : Mask) (t h : List ℕ) :=
  choose3 m (decide (t.getD 0 0 > h.getD 0 0)) (decide (t.getD 1 0 > h.getD 1 0))
    (decide (t.getD 2 0 > h.getD 2 0))
def near (m : Mask) (t h : List ℕ) :=
  choose3 m (decide (t.getD 0 0 > h.getD 0 0)) false (!(decide (t.getD 2 0=0 ∧ h.getD 1 0=12)))

theorem view (g h : Guard) (d : ℕ) : test g h d ↔
      localTest (digitsOf 14 g.2.val) (digitsOf 14 h.2.val) g.1.val h.1.val d := by
  have l (g : Guard) : (attach blank g).leaf 14 = g.1.val := by
    change ((attach blank g).lf (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  have w (g : Guard) : (attach blank g).digits 14 = digitsOf 14 g.2.val := by
    change digitsOf 14 ((attach blank g).wd (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  simp only [test,meets,leafSent,Choice.digit,l,w,localTest]
  rfl

theorem ev (m : Mask) (x y : Rank) (l r : Fin 4) :
    event m (l,x) (r,y) =
      if l = r then same m (digitsOf 14 x.val) (digitsOf 14 y.val)
      else if l.val/2=r.val/2 then near m (digitsOf 14 x.val) (digitsOf 14 y.val)
      else choose3 m false true true := by
  unfold event fails
  simp only [view]
  generalize digitsOf 14 x.val = t
  generalize digitsOf 14 y.val = h
  fin_cases l <;> fin_cases r <;>
    norm_num [localTest,agr,Fin.val_ofNat,same,near] <;>
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem combineLeaves (m : Mask) (x y : Rank) (l : Fin 4) :
    (∑ r : Fin 4, event m (l,x) (r,y)) = freq m (digitsOf 14 x.val) (digitsOf 14 y.val) := by
  rw [Fin.sum_univ_four]
  simp_rw [ev]
  change _ = same m _ _ + near m _ _ + 2 * choose3 m false true true
  fin_cases l <;> norm_num [Fin.ext_iff,Fin.val_ofNat] <;> omega

theorem rankWeight (f : List ℕ → ℕ) :
    (∑ x : Rank, f (digitsOf 14 x.val)) = (wr.map fun p => p.2 * f p.1).sum := by
  rw [ranks]
  change ((wr.flatMap fun p => List.replicate p.2 p.1).map f).sum = _
  induction wr with
  | nil => rfl
  | cons p ps ih => simp [List.map_replicate,List.sum_replicate,ih]

theorem grouped (m : Mask) (g : Guard) : (∑ h, event m g h) = col m (digitsOf 14 g.2.val) := by
  obtain ⟨l,x⟩ := g
  rw [Fintype.sum_prod_type,sum_comm]
  apply Eq.trans _ (rankWeight (freq m (digitsOf 14 x.val)))
  exact sum_congr rfl (fun y _ => combineLeaves m x y l)
#print axioms grouped
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
