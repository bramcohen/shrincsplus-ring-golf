import Uniform2754HighEndpointInvoice

/-! Combine the projected invoices with the ordered cells. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.Invoice
open scoped Classical

def target (k : Fin 3) (n j : ℕ) := cellWeight k (n-1) j

def allocated (r : Row) : Bool :=
  (List.range 9).all fun m =>
    decide (r.ticks.getD m 0 ≤ EndTable.endTicks r.k.val r.n r.j m)

theorem due_le {rows : List Row} (alloc : rows.all allocated = true)
    (k : Fin 3) (n j : ℕ) (m : Fin 9) :
    due rows k n j m ≤ EndTable.endTicks k.val n j m.val := by
  unfold due lookup
  cases e : rows.find? (fun r => r.k == k && r.n == n && r.j == j) with
  | none => simp
  | some r =>
    have h := List.all_eq_true.mp alloc r (List.mem_of_find?_eq_some e)
    have eq := List.find?_some e
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact of_decide_eq_true (List.all_eq_true.mp h m.val (List.mem_range.mpr m.isLt))

theorem booked {rows : List Row} (v : Valid rows) (alloc : rows.all allocated = true)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (ordered : ∀ k e j m, Cell k e j m → ¬selected rows k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) :
    BookedCovers (selected rows) target (invoiceMoment rows) O := by
  intro k e j m hc
  split
  next p =>
    refine (paid v k (e+1) j m p).2.trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (due_le alloc _ _ _ _)) (by norm_num)
  next p => exact ordered k e j m hc p

#print axioms booked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link.Invoice
