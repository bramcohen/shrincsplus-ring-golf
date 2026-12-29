import Top2752ScanUseLay
import Top2752ScanValid

/-!
# Child indices during completion of a recovery join

Every entry appended by `moreB` indexes the complete child prefixes,
even when a child has additional entries. The proof covers every
oracle answer. At the wide-loop boundary this supplies `SmallLR` on
the whole result, given `SmallLR` on the original parent entries.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

variable {P : Nat} {X Y es F : List Ent} {m : MachineState} {s : Nat} {q : List (Nat × Nat)}

/-- The state wrappers here expose just the entry lists to `PairOk`.
The children themselves may be either tips or joins. -/
def MoreIndices (P : Nat) (X Y es F : List Ent) : Prop :=
  ∃ added, F = es ++ added ∧ ∀ e ∈ added, PairOk P (.tip X) (.tip Y) (e.li, e.ri)

private theorem same_indices (P : Nat) (X Y es : List Ent) : MoreIndices P X Y es es :=
  ⟨[], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem MoreIndices.prefix (h : MoreIndices P X Y es F) : es <+: F := by
  obtain ⟨added, eq, _⟩ := h
  exact ⟨added, eq.symm⟩

/-- The indexed values and their agreement persist in the full lists
used by `askB`, which may extend the prefixes scanned by `newP`. -/
theorem MoreIndices.extend (h : MoreIndices P X Y es F) (tX tY : List Ent) :
    MoreIndices P (X ++ tX) (Y ++ tY) es F := by
  obtain ⟨added, eq, ok⟩ := h
  exact ⟨added, eq, fun e he => pairOk_grow (l := .tip X) (r := .tip Y)
    (a := tX) (b := tY) rfl rfl (ok e he)⟩

theorem MoreIndices.smallLR (h : MoreIndices P X Y es F) (old : SmallLR es)
    (left : X.length ≤ 2^32) (right : Y.length ≤ 2^32) : SmallLR F := by
  obtain ⟨added, rfl, ok⟩ := h
  intro e he
  rcases List.mem_append.mp he with earlier | later
  · exact old e earlier
  · have p := ok e later
    exact ⟨lt_of_lt_of_le p.1 left, lt_of_lt_of_le p.2.1 right⟩

theorem CursorB.indices (cur : CursorB m P X Y s q) :
    ∀ p ∈ q, PairOk P (.tip X) (.tip Y) p := by
  rcases cur with ⟨_, rfl, _⟩ | ⟨t, _, _, _, _, _, _, rfl⟩
  · exact fun _ h => absurd h List.not_mem_nil
  · intro p hp
    exact newP_ok P (.tip X) (.tip Y) t p (List.mem_filter.mp hp).1

theorem askB_indices (P : Nat) (le re : List Ent) (p : Nat × Nat) :
    PathInv (fun e : Ent => (e.li, e.ri) = p) (askB P le re p) := by
  unfold askB
  refine PathInv.bind (Out.all _) fun _ _ => ?_
  exact rfl

theorem moreB_indices (P n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)),
      (∀ p ∈ q, PairOk P (.tip X) (.tip Y) p) →
      PathInv (MoreIndices P X Y es) (moreB P n le re X Y fuel es s q)
  | 0, es, _, _, _ => same_indices P X Y es
  | f + 1, es, s, q, pending => by
    by_cases full : n ≤ es.length
    · rw [moreB_full _ full]
      exact same_indices P X Y es
    cases q with
    | nil =>
      by_cases draw : s < X.length + Y.length
      · rw [moreB_draw _ full draw]
        exact moreB_indices P n le re X Y f es (s + 1) _ (newP_ok P (.tip X) (.tip Y) s)
      · rw [moreB_done _ (Nat.le_of_not_lt draw)]
        exact same_indices P X Y es
    | cons p rest =>
      rw [moreB_ask _ full p]
      refine PathInv.bind (askB_indices P le re p) fun e copy => ?_
      refine (moreB_indices P n le re X Y f (es ++ [e]) s rest
        (fun t ht => pending t (List.mem_cons_of_mem _ ht))).mono ?_
      rintro F ⟨added, eq, ok⟩
      refine ⟨e :: added, eq.trans (List.append_assoc es [e] added), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · rw [copy]
        exact pending p (List.mem_cons_self ..)
      · exact ok _ h

variable {T : Leaves} {K : Ch}

theorem runB_indices (fuel : Nat) (cur : CursorB m P K.X K.Y s q) :
    PathInv (MoreIndices P K.X K.Y es) (runB P K fuel es s q) :=
  moreB_indices P (capAt P) (K.X ++ K.tX) (K.Y ++ K.tY) K.X K.Y fuel es s q cur.indices

/-- Apply with `SimRun.inv` to retain both the old parent list and
the natural index bounds when the wide completion loop exits. -/
theorem runB_smallLR (fuel : Nat) (hi : P < 412) (held : HeldW T P K m es)
    (cur : CursorB m P K.X K.Y s q) (small : SmallLR es) :
    PathInv (fun F => es <+: F ∧ SmallLR F) (runB P K fuel es s q) := by
  have lx := held.dX
  have ly := held.dY
  have wx := wideL (2 * P) (by omega)
  have wy := wideL (2 * P + 1) (by omega)
  exact (runB_indices (es := es) (K := K) fuel cur).mono fun _ h =>
    ⟨h.prefix, h.smallLR small (by omega) (by omega)⟩

#print axioms MoreIndices.prefix
#print axioms MoreIndices.extend
#print axioms MoreIndices.smallLR
#print axioms CursorB.indices
#print axioms askB_indices
#print axioms moreB_indices
#print axioms runB_indices
#print axioms runB_smallLR
end Alias29.U2752.Top.Mem
