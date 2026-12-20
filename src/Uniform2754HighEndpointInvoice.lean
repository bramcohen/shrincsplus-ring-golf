import Uniform2754HighEndpointMomentBill

/-! A positive tick entry selects the projected branch. The remaining
cells are left to the ordered branch. A single check covers all nine sizes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.Invoice
open _root_.Uniform2754.EndColumn
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.ProjBill
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full (grid)

structure Row where
  k : Fin 3
  n : ℕ
  j : ℕ
  num : List ℕ
  ticks : List ℕ

abbrev Row.Valid (r : Row) : Prop :=
  r.n ≤ 77 ∧ bound r.num r.n < radix ∧ ∀ m : Fin 9,
    r.ticks.getD m.val 0 ≠ 0 →
      markerBill r.k r.n r.j (m.val+3) r.num ≤ (r.ticks.getD m.val 0 : ℚ) / 2^20

def Valid (rows : List Row) : Prop := ∀ r ∈ rows, r.Valid

theorem cons {r : Row} {rows : List Row} (hr : r.Valid) (h : Valid rows) :
    Valid (r :: rows) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | m
  · exact hr
  · exact h _ m

theorem append {a b : List Row} (x : Valid a) (y : Valid b) : Valid (a ++ b) := by
  intro r h
  exact (List.mem_append.mp h).elim (x r) (y r)

def lookup (rows : List Row) (k : Fin 3) (n j : ℕ) :=
  (rows.find? (fun r => r.k == k && r.n == n && r.j == j)).getD ⟨k,n,j,[],[]⟩

def selected (rows : List Row) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (lookup rows k n j).ticks.getD m.val 0 ≠ 0

def due (rows : List Row) (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  (lookup rows k n j).ticks.getD m.val 0

noncomputable def invoiceMoment (rows : List Row) (k : Fin 3) (n j d : ℕ) :=
  LateCount.Full.total (grid n) (massOf k (lookup rows k n j).num) k n j d / 2

theorem paid {rows : List Row} (v : Valid rows) (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (p : selected rows k n j m) :
    n ≤ 77 ∧ reviewProjected (cellWeight k (n-1) j)
      (invoiceMoment rows k n j) n j (m.val+3) ≤ (due rows k n j m : ℚ) / 2^20 := by
  unfold selected lookup at p
  unfold invoiceMoment due lookup
  cases e : rows.find? (fun r => r.k == k && r.n == n && r.j == j) with
  | none => simp [e] at p
  | some r =>
    have hr := v r (List.mem_of_find?_eq_some e)
    have eq := List.find?_some e
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    rw [e] at p
    refine ⟨hr.1,?_⟩
    exact (markerBill_eq r.k r.n r.j (m.val+3) r.num hr.2.1).le.trans (hr.2.2 m p)

#print axioms paid
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.Invoice
