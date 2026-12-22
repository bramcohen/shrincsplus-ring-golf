import Uniform2754LateWeightedRecipe
import Uniform2754LateWeightedFull
import Uniform2754LateWeightedSeries

/-! Interpret compact data as a date plan. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

def Table.Tail (D : Table) (prev : F) :=
  ∀ p f k, 5 ≤ k → (D.V (k+1) p 0 f).val = prev.val * (D.V k p 0 f).val

theorem Table.tail_last : Table.last.Tail (F.ofN 1) := by
  intro p f k _
  simp [Table.last]

theorem Table.val_phi (D : Table) (r : Row) (t : ℕ) :
    (D.phi r t).val = Weighted.phi r t D.L.val := by
  simp [Table.phi,Weighted.phi,apply_ite F.val]

theorem Table.val_avg (D : Table) (a : F) (p f : Bool) (k c : ℕ) :
    (D.avg a p f k c).val = thin a.val (fun n => (D.V n p 0 f).val) k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp [avg,thin,ih]

namespace Recipe
variable (P : Recipe) (A : Factors) (r : Row) (t : ℕ) (D : Table)

def plan : Plan :=
  ⟨P.step.val,P.ratio.val,(P.shift r t D).val,
    fun k p d f => (P.cell k p d f).val,P.vertex⟩

theorem step_nn : 0 ≤ P.step.val := by simp [step]; positivity

theorem ratio_nn : 0 ≤ P.ratio.val := by simp [ratio]; positivity

theorem cell_nn (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :
    0 ≤ (P.cell k p d f).val := by simp [cell]; positivity

theorem grid_eq (C : ℚ) :
    (P.grid A r t D).val = (P.plan r t D).grid (A.val C) r t D.val := by
  simp only [grid,Table.val,Plan.grid,plan,crossing,Factors.val,F.val_times,
    F.val_power,F.val_plus,F.val_ofN,Nat.cast_one,apply_ite F.val]

theorem grid_tail : (P.grid A r t D).Tail (P.nextRatio A r t) := by
  intro p f k hk
  simp only [grid,nextRatio,apply_ite F.val,F.val_times,F.val_power,F.val_ofN,
    Nat.cast_one,min_eq_right hk,min_eq_right (show 5 ≤ k+1 by omega),
    show k+1-5=k-5+1 by omega,show k+1+2*p.toNat=k+2*p.toNat+1 by omega,pow_succ]
  split <;> ring

theorem vertex_ok {k d : ℕ} {p f : Bool} (pos : 0 < D.L.val)
    (h : P.checkCell A r t D k p d f) (C : ℚ) :
    let B : Stage := ⟨A.val C,r,t,D.val,k,p,d,f⟩
    let y := r.lanes-(k+2*p.toNat)
    (Quad.reserve (P.cell k p d f).val P.step.val (B.full y)).Check y (P.vertex k p d f) := by
  let B : Frame := ⟨A,r,t,D,k,p,d,f⟩
  unfold checkCell at h
  dsimp only at h
  have eq := Poly.checked _ _ _ h
  rw [Poly.val_reserve,Frame.val_full B C pos] at eq
  exact eq

#print axioms vertex_ok
end Recipe
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
