import Uniform2754LateWeightedPay

/-! Data required per date. Entries at counts above five are determined by
the extension factor. The boundary date also charges the busy lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


structure Plan where
  step : ℚ
  ratio : ℚ
  shift : ℚ
  cell : ℕ → Bool → ℕ → Bool → ℚ
  vertex : ℕ → Bool → ℕ → Bool → ℕ

namespace Plan

def grid (P : Plan) (A : Tariff) (r : Row) (t : ℕ) (D : Grid) : Grid :=
  ⟨D.L*(1+P.step),fun k p d f => crossing r t A.U k p *
    (P.ratio^(k-5) * P.cell (min k 5) p d f)⟩

def Eligible (r : Row) (t k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :=
  d ≤ t%4 ∧ (d ≠ 0 → p = false ∧ 0 < k ∧ k ≤ 3) ∧
    (f → r.start < t ∧ t%4 ≠ 0)

structure Pass (P : Plan) (A : Tariff) (r : Row) (t : ℕ) (D : Grid) : Prop where
  step : 0 ≤ P.step
  ratio : 0 ≤ P.ratio
  cap : phi r t D.L + P.shift ≤ 2*P.ratio
  cell : ∀ k ≤ 5, ∀ p d f, 0 ≤ P.cell k p d f
  growth : ∀ p f, Growth (phi r t D.L) P.shift (fun n => D.V n p 0 f)
  check : ∀ k ≤ 5, ∀ p d f, Eligible r t k p d f →
    let B : Stage := ⟨A,r,t,D,k,p,d,f⟩
    (Quad.reserve (P.cell k p d f) P.step (B.full (r.lanes-(k+2*p.toNat)))).Check
      (r.lanes-(k+2*p.toNat)) (P.vertex k p d f)

variable {P : Plan} {A : Tariff} {r : Row} {t : ℕ} {D : Grid} {u : State} {d : ℕ}

theorem Pass.good (h : P.Pass A r t D) (ok : A.Good) (gd : D.Good) :
    (P.grid A r t D).Good := by
  refine ⟨one_le_mul_of_one_le_of_one_le gd.l (le_add_of_nonneg_right h.step),?_⟩
  intro k p d f
  have hu := ok.u
  exact mul_nonneg (by unfold crossing; split <;> positivity)
    (mul_nonneg (pow_nonneg h.ratio _) (h.cell _ (min_le_right _ _) p d f))

theorem eligible (hv : Valid r t u) (hd : Run t u d) :
    Eligible r t (min u.center 5) u.pending d (seen r t u) := by
  refine ⟨hd.depth,?_,?_⟩
  · intro nz
    obtain ⟨lo,hi⟩ := hd.size nz
    exact ⟨by cases ep : u.pending; rfl; exact (nz (hd.pending ep)).elim,by omega,by omega⟩
  · intro f
    obtain ⟨j,hj,lo,_⟩ := hv.history (slot r t) f
    exact ⟨by omega,fun e => by rw [seen,hv.fresh e] at f; contradiction⟩

theorem Pass.local_bound (h : P.Pass A r t D) (ok : A.Good) (gd : D.Good)
    (le : t ≤ r.last) (hv : Valid r t u) (hd : Run t u d) :
    let s := u.reset r t
    mix s.center (quote r t s d (value A r (t+1) D)) ≤
      value A r t (P.grid A r t D) {u with marks := {}} d := by
  let s := u.reset r t
  let B := stage A r t D s d
  have tail : B.Tail P.shift P.ratio := ⟨⟨ok,gd⟩,h.ratio,h.cap,h.growth⟩
  have same : s.center = u.center ∧ s.pending = u.pending ∧ seen r t s = seen r t u := by
    unfold s State.reset
    split <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨k,p,f⟩ := same
  have ck : B.Checked (P.cell (min u.center 5) u.pending d (seen r t u)) P.step
      (P.vertex (min u.center 5) u.pending d (seen r t u)) := by
    simp only [B,stage,Stage.Checked,Stage.slots,Stage.capK,Stage.atK,k,p,f]
    exact h.check _ (min_le_right _ _) _ _ _ (eligible hv hd)
  refine (stage_pay (E := P.grid A r t D) le hv.reset tail
    (h.cell _ (min_le_right _ _) _ _ _) h.step ck rfl).trans ?_
  apply reset_pay ok (h.good ok gd) (show u.reset r t = s from rfl)
  rw [k]
  exact le_rfl

#print axioms Pass.local_bound
end Plan
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
