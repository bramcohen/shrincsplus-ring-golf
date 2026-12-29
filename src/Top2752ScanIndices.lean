import Top2752ScanUseLay
import Top2752ScanValid

/-!
# First-pass index bounds on every oracle branch

`firstPass_indices` proves a `PathInv` for the lazy scan. At every join, the
indices in the entries and in the queue point into the current child lists,
and their inputs agree. These facts persist even when a child draw fails
after changing descendants. `retry_smallLR` gives the 32-bit bounds on the
flattened snapshot used by recovery. No consistency between answers to
repeated queries is needed.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

/-- Index and length facts of a subtree. No condition on the value returned by HASH. -/
def Indexed : Shape → St → Prop
  | .tip _, .tip es => es.length ≤ 5 ∧ SmallLR es
  | .join j sl sr, .join es l r _ q =>
    es.length ≤ capAt j ∧ Indexed sl l ∧ Indexed sr r ∧
    (∀ e ∈ es, PairOk j l r (e.li, e.ri)) ∧ (∀ p ∈ q, PairOk j l r p)
  | _, _ => False

/-- The same bounds during a fill, before the parent takes a queued pair. -/
def HalfIndexed (j : Nat) (sl sr : Shape) (x : Half) : Prop :=
  Indexed sl x.l ∧ Indexed sr x.r ∧ ∀ p ∈ x.q, PairOk j x.l x.r p

private theorem init_indexed : ∀ S : Shape, Indexed S (St.init S)
  | .tip _ => ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  | .join _ l r => ⟨Nat.zero_le _, init_indexed l, init_indexed r,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩

private theorem pair_prefix {j : Nat} {l r l' r' : St} {p : Nat × Nat}
    (hl : l.es <+: l'.es) (hr : r.es <+: r'.es) (hp : PairOk j l r p) :
    PairOk j l' r' p := by
  obtain ⟨_, el⟩ := hl
  obtain ⟨_, er⟩ := hr
  exact pairOk_grow el.symm er.symm hp

/-- A child draw preserves the invariant and only appends to the child's entry list. -/
def IndexStep (S : Shape) (n : St → OracleComp HashSpec (Bool × St)) : Prop :=
  ∀ x, Indexed S x → PathInv (fun y => Indexed S y.2 ∧ x.es <+: y.2.es) (n x)

theorem fillP_indices (j : Nat) {sl sr : Shape}
    {nl nr : St → OracleComp HashSpec (Bool × St)}
    (kl : IndexStep sl nl) (kr : IndexStep sr nr) :
    ∀ (f : Nat) (x : Half), HalfIndexed j sl sr x →
      PathInv (fun y => HalfIndexed j sl sr y.2 ∧ x.l.es <+: y.2.l.es ∧ x.r.es <+: y.2.r.es)
        (fillP j nl nr f x)
  | 0, _, hx => ⟨hx, List.prefix_refl _, List.prefix_refl _⟩
  | f + 1, x, hx => by
    rw [fillP_step]
    split
    · exact ⟨hx, List.prefix_refl _, List.prefix_refl _⟩
    split
    · refine PathInv.bind (kl _ hx.1) ?_
      rintro y ⟨hy, pre⟩
      split
      · refine (fillP_indices j kl kr f ⟨y.2, x.r, x.s + 1, newP j y.2.es x.r.es x.s⟩
          ⟨hy, hx.2.1, newP_ok j y.2 x.r x.s⟩).mono ?_
        rintro z ⟨hz, hl, hr⟩
        exact ⟨hz, pre.trans hl, hr⟩
      · exact ⟨⟨hy, hx.2.1, fun p hp => pair_prefix pre (List.prefix_refl _) (hx.2.2 p hp)⟩,
          pre, List.prefix_refl _⟩
    · refine PathInv.bind (kr _ hx.2.1) ?_
      rintro y ⟨hy, pre⟩
      split
      · refine (fillP_indices j kl kr f ⟨x.l, y.2, x.s + 1, newP j x.l.es y.2.es x.s⟩
          ⟨hx.1, hy, newP_ok j x.l y.2 x.s⟩).mono ?_
        rintro z ⟨hz, hl, hr⟩
        exact ⟨hz, hl, pre.trans hr⟩
      · exact ⟨⟨hx.1, hy, fun p hp => pair_prefix (List.prefix_refl _) pre (hx.2.2 p hp)⟩,
          List.prefix_refl _, pre⟩

theorem nextP_indices (T : Leaves) : ∀ S : Shape, IndexStep S (nextP T S)
  | .tip j => by
    intro st hs
    cases st with
    | join => exact absurd hs (by simp [Indexed])
    | tip es =>
      unfold nextP
      split
      · rename_i room
        simp only [tipP, bind_assoc, pure_bind]
        refine PathInv.bind (pathInv_true _) fun a _ => ?_
        refine ⟨⟨?_, ?_⟩, List.prefix_append es [_]⟩
        · rw [List.length_append, List.length_singleton]
          exact Nat.succ_le_of_lt room
        · intro e he
          rcases List.mem_append.mp he with old | last
          · exact hs.2 e old
          · rw [List.mem_singleton.mp last]
            exact (by decide : 0 < 2^32 ∧ 0 < 2^32)
      · exact ⟨hs, List.prefix_refl _⟩
  | .join j sl sr => by
    have kl := nextP_indices T sl
    have kr := nextP_indices T sr
    intro st hs
    cases st with
    | tip => exact absurd hs (by simp [Indexed])
    | join es l r s q =>
      unfold nextP
      split
      · rename_i room
        obtain ⟨cap, wl, wr, entries, queue⟩ := hs
        refine PathInv.bind (fillP_indices j kl kr (sl.cap + sr.cap) ⟨l,r,s,q⟩
          ⟨wl, wr, queue⟩) ?_
        rintro ⟨ok, x⟩ ⟨hx, hl, hr⟩
        have old (e : Ent) (he : e ∈ es) : PairOk j x.l x.r (e.li, e.ri) :=
          pair_prefix hl hr (entries e he)
        cases ok with
        | false => exact ⟨⟨cap, hx.1, hx.2.1, old, hx.2.2⟩, List.prefix_refl _⟩
        | true =>
          cases hq : x.q with
          | nil =>
            simp only
            exact ⟨⟨cap, hx.1, hx.2.1, old, fun _ h => absurd h List.not_mem_nil⟩,
              List.prefix_refl _⟩
          | cons p q' =>
            simp only [askP, bind_assoc, pure_bind]
            refine PathInv.bind (pathInv_true _) fun a _ => ?_
            refine ⟨⟨?_, hx.1, hx.2.1, ?_, ?_⟩, List.prefix_append es [_]⟩
            · rw [List.length_append, List.length_singleton]
              exact Nat.succ_le_of_lt room
            · intro e he
              rcases List.mem_append.mp he with earlier | last
              · exact old e earlier
              · rw [List.mem_singleton.mp last]
                exact hx.2.2 p (by rw [hq]; exact List.mem_cons_self ..)
            · intro p' hp'
              exact hx.2.2 p' (by rw [hq]; exact List.mem_cons_of_mem _ hp')
      · exact ⟨hs, List.prefix_refl _⟩

/-- Only retry exports the two subtrees and root queue. -/
def PassIndices (sl sr : Shape) : Outcome → Prop
  | .picked _ _ => True
  | .retry x => HalfIndexed 1 sl sr x

abbrev FirstIndices := PassIndices rootShapes.1 rootShapes.2

private theorem decide_indices {sl sr : Shape} (x : Half) (h : HalfIndexed 1 sl sr x) :
    PassIndices sl sr (decideAt sl sr x) := by
  unfold decideAt
  split
  · split
    · exact h
    · trivial
  · exact h

private theorem pass_indices (T : Leaves) (sl sr : Shape) :
    PathInv (PassIndices sl sr) (Top.passAt T sl sr) := by
  unfold Top.passAt
  refine PathInv.bind (fillP_indices 1 (nextP_indices T sl) (nextP_indices T sr)
    (sl.cap + sr.cap) ⟨St.init sl, St.init sr, 0, []⟩
    ⟨init_indexed sl, init_indexed sr, fun _ h => absurd h List.not_mem_nil⟩) ?_
  intro y hy
  exact decide_indices y.2 hy.1

section
-- Keep elaboration from evaluating the concrete oracle program to its first query.
attribute [local irreducible] PathInv

theorem firstPass_indices (T : Leaves) : PathInv FirstIndices (firstPass T) := by
  rw [Top.firstPass_eq]
  exact pass_indices T rootShapes.1 rootShapes.2

/-- Attach the index invariant to a simulation without changing its fuel or cost. -/
theorem firstPass_with_indices {im : Image} {s : MachineState} {T : Leaves} {m : Nat}
    {P : MachineState → Outcome → ExecCost → Prop} (run : SimRun im s (firstPass T) m P) :
    SimRun im s (firstPass T) m (fun t o c => P t o c ∧ FirstIndices o) :=
  @SimRun.inv im s Outcome (firstPass T) m P FirstIndices run (firstPass_indices T)

end

private theorem cap_lt32 (j : Nat) : capAt j < 2^32 := by
  unfold capAt Uniform2752.Top.cap Uniform2752.Top.row
  split_ifs <;> decide

private theorem indexed_length : ∀ (S : Shape) (st : St), Indexed S st → st.es.length < 2^32
  | .tip _, .tip _, h => lt_of_le_of_lt h.1 (by decide : 5 < 2^32)
  | .join j _ _, .join _ _ _ _ _, h => lt_of_le_of_lt h.1 (cap_lt32 j)
  | .join _ _ _, .tip _, h => False.elim h
  | .tip _, .join _ _ _ _ _, h => False.elim h

private theorem setH_smallLR {H : Heap} {x : NodeB} (j : Nat)
    (hh : ∀ i, SmallLR (H i).es) (hx : SmallLR x.es) :
    ∀ i, SmallLR ((setH H j x) i).es := by
  intro i
  unfold setH
  split
  · exact hx
  · exact hh i

theorem flatten_smallLR : ∀ (S : Shape) (st : St) (H : Heap),
    Indexed S st → (∀ i, SmallLR (H i).es) → ∀ i, SmallLR ((flatten S st H) i).es
  | .tip j, .tip es, _, h, hh => setH_smallLR j hh (show SmallLR es from h.2)
  | .join j sl sr, .join es l r _ _, _, h, hh => by
    obtain ⟨_, hl, hr, entries, _⟩ := h
    have small : SmallLR es := by
      intro e he
      have ok := entries e he
      exact ⟨lt_trans ok.1 (indexed_length sl l hl), lt_trans ok.2.1 (indexed_length sr r hr)⟩
    exact flatten_smallLR sr r _ hr (flatten_smallLR sl l _ hl (setH_smallLR j hh small))
  | .join _ _ _, .tip _, _, _, hh => hh
  | .tip _, .join _ _ _ _ _, _, _, hh => hh

/-- The unprocessed snapshot starts with representable indices on every frame. -/
theorem retry_smallLR {x : Half} (h : FirstIndices (.retry x)) :
    ∀ i, SmallLR ((flatten rootShapes.2 x.r
      (flatten rootShapes.1 x.l (fun _ => emptyNode))) i).es :=
  flatten_smallLR _ _ _ h.2.1 (flatten_smallLR _ _ _ h.1
    (fun _ _ he => absurd he List.not_mem_nil))

#print axioms fillP_indices
#print axioms nextP_indices
#print axioms firstPass_indices
#print axioms firstPass_with_indices
#print axioms retry_smallLR

end Alias29.U2752.Top.Mem
