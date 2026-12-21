import Uniform2754LateWeightedPass

/-! Compose verified dates without re-evaluating the entire table at
each date. The tariff constant may vary between endpoint sizes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

variable {r : Row} {A : Factors} {t : ℕ} {D : Table} {prev : F}

theorem series_agree {t : ℕ} {a : Tariff} {P Q : ℕ → Plan}
    (eq : ∀ u ≥ t, P u = Q u) :
    series a r P t = series a r Q t := by
  by_cases le : t ≤ r.last
  · rw [series_eq le,series_eq le,eq t le_rfl,
      series_agree (a := a) (P := P) (Q := Q) (t := t+1)
        (fun u h => eq u (by omega))]
  · simp [series,Nat.sub_eq_zero_of_le (by omega : r.last+1 ≤ t),backGrid]
termination_by r.last+1-t

structure Suffix (A : Factors) (r : Row) (t : ℕ) (D : Table) (prev : F) : Prop where
  tail : D.Tail prev
  good : ∀ C, (A.val C).Good → D.val.Good
  witness : ∀ C, (A.val C).Good → ∃ P,
    D.val = series (A.val C) r P t ∧
      ∀ u ≥ t, u ≤ r.last → (P u).Pass (A.val C) r u (series (A.val C) r P (u+1))

theorem Suffix.last (A : Factors) (r : Row) :
    Suffix A r (r.last+1) Table.last (F.ofN 1) := by
  have eq : Table.last.val = Grid.endGrid := by simp [Table.val,Table.last,Grid.endGrid]
  refine ⟨Table.tail_last,fun _ _ => ?_,?_⟩
  · rw [eq]
    exact ⟨le_rfl,fun _ _ _ _ => zero_le_one⟩
  · intro C _
    refine ⟨fun _ => ⟨0,0,0,fun _ _ _ _ => 0,fun _ _ _ _ => 0⟩,?_,by intros; omega⟩
    simp [series,backGrid,eq]

theorem Suffix.extend (P : Recipe) (le : t ≤ r.last)
    (h : Suffix A r (t+1) D prev) (ck : P.check A r t D prev) :
    Suffix A r t (P.grid A r t D) (P.nextRatio A r t) := by
  refine ⟨P.grid_tail _ _ _ _,?_,?_⟩
  · intro C ok
    rw [P.grid_eq A r t D C]
    exact (Recipe.pass (h.good C ok) h.tail ck C).good ok (h.good C ok)
  · intro C ok
    obtain ⟨Q,eq,rest⟩ := h.witness C ok
    let L := fun u => if u = t then P.plan r t D else Q u
    have keep (u : ℕ) (lo : t < u) : L u = Q u := if_neg (by omega)
    have same (u : ℕ) (lo : t < u) :
        series (A.val C) r L u = series (A.val C) r Q u :=
      series_agree fun v hv => keep v (by omega)
    have e : L t = P.plan r t D := if_pos rfl
    refine ⟨L,?_,?_⟩
    · rw [series_eq le,same _ (by omega),e,←eq,P.grid_eq A r t D C]
    intro u lo hi
    rw [same _ (by omega)]
    rcases lo.eq_or_lt with rfl|lt
    · rw [e,←eq]
      exact Recipe.pass (h.good C ok) h.tail ck C
    · rw [keep _ lt]
      exact rest u lt hi

#print axioms Suffix.extend
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
