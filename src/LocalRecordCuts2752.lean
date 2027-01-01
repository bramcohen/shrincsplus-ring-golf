import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! LocalRecordRecovery2752.md. Replay on the visited set and recover
all cut literals by induction on the distance to the last column. -/
namespace Alias29.U2752.LocalRecord
set_option autoImplicit false
open Finset

theorem replay {Q W S : Type} (next : (Q → W) → S → S) (reads : S → Q → Prop)
    (locality : ∀ f g s, (∀ q, reads s q → f q = g q) → next f s = next g s)
    (f g : Q → W) (s t : ℕ → S) (init : s 0 = t 0) (n : ℕ)
    (left : ∀ i < n, s (i+1) = next f (s i))
    (right : ∀ i < n, t (i+1) = next g (t i))
    (agree : ∀ i < n, ∀ q, reads (s i) q → f q = g q) :
    ∀ i ≤ n, s i = t i := by
  intro i
  induction i with
  | zero => exact fun _ => init
  | succ i ih =>
    intro hi
    rw [left i hi,right i hi,← ih (Nat.le_of_succ_le hi)]
    exact locality _ _ _ (agree i hi)

structure Cuts where
  p : ℕ
  d : ℕ → ℕ
  D : ℕ → ℕ
  same : ℕ → ℕ → Prop
  feed : ℕ → ℕ → ℕ → Prop
  opened : Prop
  mass : (∑ c ∈ range (p+9), d c) = ∑ c ∈ range (p+9), D c
  step : ∀ c < p+9, ∀ j < d c, same c j →
    opened ∧ j < D c ∧ same c (j+1) ∧ ∀ i, feed c j i → same i 0
  cover : ∀ i < p+6, ∃ c < p+9, i < c ∧ ∃ j < d c, feed c j i

def Cuts.Done (a : Cuts) : Prop :=
  a.opened ∧ ∀ c < a.p+9, a.d c = a.D c ∧ a.same c (a.d c)

theorem Cuts.column (a : Cuts) (c : ℕ) (hc : c < a.p+9) (root : a.same c 0) :
    ∀ j ≤ a.d c, a.same c j ∧ j ≤ a.D c := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨root,Nat.zero_le _⟩
  | succ j ih =>
    intro hj
    have s := a.step c hc j hj (ih (Nat.le_of_succ_le hj)).1
    exact ⟨s.2.2.1,s.2.1⟩

theorem recoverCuts (a : Cuts)
    (tip : ∀ c < a.p+9, a.p+6 ≤ c → a.same c 0) : a.Done := by
  have ends : ∀ n i : ℕ, i < a.p+9 → a.p+9-i ≤ n → a.same i 0 := by
    intro n
    induction n with
    | zero => intro i hi h; omega
    | succ n ih =>
      intro i hi h
      by_cases last : a.p+6 ≤ i
      · exact tip i hi last
      obtain ⟨c,hc,lt,j,hj,feed⟩ := a.cover i (by omega)
      have root := ih c hc (by omega)
      exact (a.step c hc j hj (a.column c hc root j hj.le).1).2.2.2 i feed
  have col (c : ℕ) (hc : c < a.p+9) :=
    a.column c hc (ends _ c hc le_rfl)
  constructor
  · obtain ⟨c,hc,_,j,hj,_⟩ := a.cover 0 (by omega)
    exact (a.step c hc j hj (col c hc j hj.le).1).1
  intro c hc
  have last := col c hc (a.d c) le_rfl
  refine ⟨?_,last.1⟩
  apply Nat.le_antisymm last.2
  by_contra h
  refine (ne_of_lt ?_) a.mass
  exact sum_lt_sum (fun i hi => (col i (mem_range.mp hi) _ le_rfl).2)
    ⟨c,mem_range.mpr hc,Nat.lt_of_not_ge h⟩

theorem recorded {Q : Type} (passes : Q → Prop) (rejected : List Q) (winner q : Q)
    (earlier : ∀ p ∈ rejected, ¬ passes p)
    (seen : q ∈ rejected ++ [winner]) (ok : passes q) : q = winner := by
  rcases List.mem_append.mp seen with bad | last
  · exact False.elim (earlier q bad ok)
  · exact List.mem_singleton.mp last

#print axioms replay
#print axioms Cuts.column
#print axioms recoverCuts
#print axioms recorded
end Alias29.U2752.LocalRecord
