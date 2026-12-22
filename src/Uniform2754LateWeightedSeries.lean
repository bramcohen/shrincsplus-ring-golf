import Uniform2754LateWeightedPlan
import Uniform2754LateWeightedFinish

/-! Assemble the finite sequence of date tables in reverse order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def backGrid (A : Tariff) (r : Row) (P : ℕ → Plan) : ℕ → Grid
  | 0 => Grid.endGrid
  | n+1 =>
    let t := r.last-n
    (P t).grid A r t (backGrid A r P n)

def series (A : Tariff) (r : Row) (P : ℕ → Plan) (t : ℕ) :=
  backGrid A r P (r.last+1-t)

def CheckedRow (A : Tariff) (r : Row) (P : ℕ → Plan) :=
  ∀ t ≤ r.last, (P t).Pass A r t (series A r P (t+1))

variable {A : Tariff} {r : Row} {P : ℕ → Plan}

theorem series_eq {t : ℕ} (le : t ≤ r.last) :
    series A r P t = (P t).grid A r t (series A r P (t+1)) := by
  unfold series
  rw [show r.last+1-t=r.last+1-(t+1)+1 by omega,backGrid,
    show r.last-(r.last+1-(t+1))=t by omega]

theorem series_good (ok : A.Good) (h : CheckedRow A r P) (t : ℕ) :
    (series A r P t).Good := by
  by_cases le : t ≤ r.last
  · rw [series_eq le]
    exact (h t le).good ok (series_good ok h (t+1))
  · unfold series
    rw [Nat.sub_eq_zero_of_le (by omega : r.last+1 ≤ t),backGrid]
    exact ⟨le_rfl,fun _ _ _ _ => zero_le_one⟩
termination_by r.last+1-t

theorem CheckedRow.upper (h : CheckedRow A r P) (ok : A.Good) :
    Upper r (estimate A r (series A r P)) := by
  refine ⟨fun t _ d => value_nn ok (series_good ok h t) d,?_⟩
  intro t le s hs d hd
  unfold estimate
  rw [series_eq (A := A) (P := P) le]
  exact (h t le).local_bound ok (series_good ok h (t+1)) le hs hd

theorem weighted_bound {I : Type} (S : Finset I) (w : I → ℚ) (a h z : I → ℕ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (ok : A.Good)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ A.C * A.U^(a i) * A.H^(h i) * A.Z^(z i))
    (cert : Rank.Certificate) (lt : r.last < 44) (check : CheckedRow A r P) :
    (∑ i ∈ S, w i * root r (future rankPrice r (a i) (h i) (z i) 0)) ≤
      A.C * initialPrice r (series A r P 0) :=
  grid_bound S w a h z inj ok cap cert lt _ (by simp [series,backGrid]) (check.upper ok)

#print axioms weighted_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
