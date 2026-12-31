# Successful checked observations on a focused input

ReaderNormalizedStart2752 §§2–3 at b4e60d4d9, using the successful
event formulation approved for the direct cache. Work in Count.Ordered
with Measure.Owner and Issue.observe. Keep the owner decision first
zeroExit independent of all checks below.

~~~lean
def zeroExit (s : MachineState) (_ : ℕ) :=
  (∃ l : Height, s.pc = resume l) ∧ s.getReg .x10 = 0

def result (p : P) (h : Hash) (b : MachineState) (n : ℕ) :=
  endpoint p b (observe (sub.image .sign) h cut n b).1

def Checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) (n : ℕ) : Prop :=
  At zeroExit h b n ∧ upper ∧ (result p h b n).Covered ∧
    ∀ j ≤ n, ∀ q ∈ reads h b j, allowed (result p h b n) q

def checked (p : P) (h : Hash) (b : MachineState)
    (upper : Prop) (allowed : Snapshot p → Query → Prop) : Option (Snapshot p) :=
  if e : ∃ n, Checked p h b upper allowed n then some (result p h b e.choose)
  else none
~~~

Here b is the normalized start, h the focused hash. In Lean qualify
Issue.observe to avoid the ordered slot function. The allowed test
is the local public test or a dependency of a present rank.
Upper records higher presence. Fix both before checking the trace.
For n satisfying At, any other index satisfying At equals n,
since either strict inequality contradicts the later exclusion
using the earlier Hit. Consequently a Checked proof determines
checked exactly. Conversely unpacking a some result gives a
Checked proof with the result equation. Any absent first success,
including a zero return before any hit, or absent higher data,
gives none. A failed check at the only successful index cannot
be bypassed by choosing another time.

For a reached launch at n, retain the actual prefix and the first
hit exclusions. Its endpoint equals the one used by result by
exact_prefix. To replay Checked from h to g, require the same
start, higher presence on the right and, for each allowed query
at the left result, equal answers and permission on the right
at that same snapshot. For each j ≤ n the last clause of Checked
therefore gives agreement on reads h b j. Apply at_iff, and
same_reads at each j for the ordered query lists. At n use the
prefix in Hit and prefix_iff to identify both endpoints with
the original witness by exact_prefix. Hence Covered is unchanged
and the right trace passes the query check. Uniqueness then gives
the same some result. On the inactive comparison use equality
of the whole focused input and tests by substitution. There is
no inference of successful validation merely from a mask bit.
