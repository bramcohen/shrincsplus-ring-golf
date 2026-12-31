import Alias29CachedRows

namespace Alias29.FastRows
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 1300000

def probe : Cache → Nat → Query → Option Int
  | .entry k v, _, q => if k = q then some v else none
  | .fork _ _ _, 0, _ => none
  | .fork c l r, n+1, q => if q.index < c then probe l n q else probe r n q

theorem probe_read (t : Cache) (n : Nat) (q : Query) (v : Int)
    (h : probe t n q = some v) : t.read q = v := by
  induction t generalizing n with
  | entry k w =>
    by_cases e : k = q
    · simp only [probe, if_pos e, Option.some.injEq] at h
      rw [Cache.read, if_pos e, h]
    · simp [probe, e] at h
  | fork c l r il ir =>
    cases n with
    | zero => simp [probe] at h
    | succ n =>
      rw [Cache.read]
      rw [probe] at h
      by_cases e : q.index < c
      · rw [if_pos e] at h ⊢
        exact il n h
      · rw [if_neg e] at h ⊢
        exact ir n h
#print axioms probe_read

def hit (x : Slices.Row) : Bool :=
  decide (probe known 11 (Slices.key x.1) = some (x.2 : Int))
theorem all_hits : Slices.rows.all hit = true := by decide +kernel
#print axioms all_hits

theorem hit_row (x : Slices.Row) (hx : x ∈ Slices.rows) :
    probe known 11 (Slices.key x.1) = some (x.2 : Int) :=
  of_decide_eq_true (List.all_eq_true.mp all_hits x hx)
#print axioms hit_row
end Alias29.FastRows
