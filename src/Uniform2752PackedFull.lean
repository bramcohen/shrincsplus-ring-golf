import Uniform2752CoverOtherLow

/-! Built in isolation before landing. `Packed` for the FULL joins used by `coverOfLowAll`.

Finding: `LowClash.Packed` is defined for `Reads X i d`, and `Reads` carries the charged sites only
(`Uniform2752LowClashLink`: full joins "are not sites and carry no `Reads`"). So `Packed` cannot be
stated for a bare `LowJoin` family `full`, and the current `coverOfLowAll` leaves the link from the
real event to `(full f).clash` entirely in `hfull`. What `Packed` needs at a full join is a POOL
(the `n`-address window of node words, width `w`, `119 ≤ w ≤ 256`), a view-determined selection of
`2 * n` addresses, and a node function reducing to the pool lows. This file defines exactly that
(`FullReads`), reuses the proofs of `packed_leaf`/`packed_parent` verbatim, and feeds
`coverOfLowAll` with `full f := (rf f).lowJoin`, deriving `hfull`, `hM`, `hw` from `FullReads`.

Needed from the real full joins (NOT proved here, named): (1) each full join is given as a
`FullReads` (pool of its node addresses, selection from the view only); (2) its pool width is the
leaf width `LeafAnswer.width t` (leaf layer `t`) or `≤ 120` (internal node); (3) `n ≤ 9` (the
child widths of all `full` joins in `Trees.ht0/1/2` are 8, 9, 8, 3 at the bottom; to be checked
per join); (4) `Fintype.card Φ ≤ 1023` (`full_count_le`); (5) `covers`, per consumer. -/

namespace Uniform2752.LowClash
open Uniform2752.JoinTails Uniform2752.Trees Finset ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section
open scoped Classical

/-- A full join: a pool of node words and `2 * n` selected addresses chosen from the view alone. -/
structure FullReads (X : Type) where
  pool : Uniform2752.Pool X
  n : ℕ
  seen : pool.View → Fin 2 × Fin n → Fin pool.count

namespace FullReads
variable {X : Type} [Fintype X] [DecidableEq X] (r : FullReads X)

def lowJoin : LowJoin (X → BitVec 256) (2 ^ r.pool.width) where
  γ := Fin r.pool.count
  P := r.pool.View
  I := Fin 2 × Fin r.n
  fγ := inferInstance
  dγ := inferInstance
  fP := inferInstance
  nP := ⟨(r.pool.split (fun _ => 0)).1⟩
  fI := inferInstance
  split := r.pool.split
  seen := r.seen

theorem lowJoin_mod : 2 ^ 119 ≤ 2 ^ r.pool.width :=
  pow_le_pow_right₀ (by norm_num : 1 ≤ 2) r.pool.wide

theorem lowJoin_card : @Fintype.card r.lowJoin.I r.lowJoin.fI = 2 * r.n := by
  show @Fintype.card (Fin 2 × Fin r.n) _ = 2 * r.n
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Packed node values of the pool reduce to its lows. -/
def Packed (val : (X → BitVec 256) → Fin r.pool.count → ℕ) : Prop :=
  ∀ g a, val g a % 2 ^ r.pool.width = (r.pool.low g a).val

/-- The real event at a full join: two distinct selected addresses with equal node values. -/
def realClash (val : (X → BitVec 256) → Fin r.pool.count → ℕ) (g : X → BitVec 256) : Prop :=
  ∃ x y : Fin 2 × Fin r.n, r.seen (r.pool.view g) x ≠ r.seen (r.pool.view g) y ∧
    val g (r.seen (r.pool.view g) y) = val g (r.seen (r.pool.view g) x)

theorem realClash_imp {val} (hp : r.Packed val) (g : X → BitVec 256)
    (h : r.realClash val g) : r.lowJoin.clash g := by
  obtain ⟨x, y, hne, heq⟩ := h
  refine ⟨x, y, ?_, ?_⟩
  · show r.seen (r.pool.split g).1 x ≠ r.seen (r.pool.split g).1 y
    rw [Pool.split_apply]
    exact hne
  · show (r.pool.split g).2 (r.seen (r.pool.split g).1 y) =
      (r.pool.split g).2 (r.seen (r.pool.split g).1 x)
    rw [Pool.split_apply]
    apply Fin.ext
    show (r.pool.low g _).val = (r.pool.low g _).val
    rw [← hp, ← hp, heq]

/-- Leaf nodes: pool width = leaf width at layer `t` (proof of `packed_leaf`). -/
theorem packed_leaf (t : Fin 4) (hw : r.pool.width = Alias29.U2752.LeafAnswer.width t) :
    r.Packed (fun g a => (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat) := by
  intro g a
  rw [Pool.low_val, hw]
  exact (Alias29.U2752.LeafAnswer.split t _).1

/-- Internal nodes: any pool width `≤ 120` (proof of `packed_parent`). -/
theorem packed_parent (hw : r.pool.width ≤ 120) :
    r.Packed (fun g a => (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat) := by
  intro g a
  rw [Pool.low_val]
  show (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat % 2 ^ r.pool.width =
    (g (r.pool.addr a)).toNat % 2 ^ r.pool.width
  rw [Alias29.U2752.PathMerge.parent_value]
  set u := g (r.pool.addr a)
  have hd : 2 ^ r.pool.width ∣ 2 ^ 120 := pow_dvd_pow 2 hw
  have e : (u.extractLsb' 0 120).toNat = u.toNat % 2 ^ 120 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 : (u.toNat % 2 ^ 120) % 2 ^ r.pool.width = u.toNat % 2 ^ r.pool.width :=
    Nat.mod_mod_of_dvd _ hd
  have h2 : ((u.extractLsb' 128 64).toNat % 131 * 2 ^ 120) % 2 ^ r.pool.width = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hd _)
  beta_reduce
  rw [e, Nat.add_mod, h1, h2, add_zero, Nat.mod_mod]

end FullReads

section Use
variable {X : Type} [Fintype X] [DecidableEq X] (i : Fin 3) {Φ : Type} [Fintype Φ]

/-- `coverOfLowAll` with the full joins given as `FullReads` with packed node values:
`full`, `hM`, `hw`, `realFull`, `hfull` are all derived. `n ≤ 9` per full join and the count
`≤ 1023` stay hypotheses. -/
def coverOfLowAllPacked (x : (j : sites i) → Reads X i j.val.1)
    (rf : Φ → FullReads X) (hΦ : Fintype.card Φ ≤ 1023) (hn : ∀ f, (rf f).n ≤ 9)
    (val : (j : sites i) → (X → BitVec 256) → Fin (x j).pool.count → ℕ)
    (hp : ∀ j, Packed (x j) (val j))
    (fval : (f : Φ) → (X → BitVec 256) → Fin (rf f).pool.count → ℕ)
    (hfp : ∀ f, (rf f).Packed (fval f))
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
      ((∃ j, (x j).realClash (val j) g) ∨ ∃ f, (rf f).realClash (fval f) g)) :
    Cover i fail :=
  coverOfLowAll (i := i) (M := fun f => 2 ^ (rf f).pool.width) (x := x)
    (full := fun f => (rf f).lowJoin) (hM := fun f => (rf f).lowJoin_mod) (hΦ := hΦ)
    (hw := fun f => by
      rw [(rf f).lowJoin_card]
      have := hn f
      omega)
    (val := val) (hp := hp) (realFull := fun g => ∃ f, (rf f).realClash (fval f) g)
    (hfull := fun g ⟨f, hf⟩ => ⟨f, (rf f).realClash_imp (hfp f) g hf⟩)
    (fail := fail) (covers := covers)

end Use

#print axioms FullReads.lowJoin_mod
#print axioms FullReads.lowJoin_card
#print axioms FullReads.realClash_imp
#print axioms FullReads.packed_leaf
#print axioms FullReads.packed_parent
#print axioms coverOfLowAllPacked

end
end Uniform2752.LowClash
