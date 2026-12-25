import Uniform2752LowClash
import Uniform2752AnswerJoins
import HypertreeLeafAnswer
import PathMergeCode

/-! Adapter from `JoinTails.Reads` (a pool of width `w`, `119 ≤ w`) to `LowClash.LowJoin`.

Targets the N-abstract `LowClash` (branch amine-lowclash2): `LowJoin Ω N` has
`split : Ω ≃ P × (γ → Fin N)` and the lemmas take `hN : 2^119 ≤ N`. Here `N := 2^r.pool.width`
(`Pool.Low` is the abbrev `Fin (2^p.width)`, so `r.pool.split` fits by `rfl`-free unification).
`w` is a variable, so `2^w` is never evaluated; the hypothesis is `Pool.range_le`
(`2^119 ≤ 2^w`, from `p.wide`). Never `decide`/`simp`/`norm_num` on `2^r.pool.width`.

Proved here: the join of a `Reads` (View = P, lows = the low `w` bits, selected addresses = both
children of `select view`); hypothesis (b) is automatic (the selector has type `View → Fixed`);
hypothesis (a) is a theorem once the real event is stated as equality of packed values that agree
with the lows modulo `2^w` (instances: leaf nodes `LeafAnswer.split`, internal nodes
`PathMerge.parent_value`). Not proved here: the consumer's `covers`, that a failure outside
short/incomplete is a distinct-address equality of packed values. -/

namespace Uniform2752.LowClash
open ShrincsGolfCandidate.Match Uniform2752.JoinTails Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

section Adapt
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3} {d : Fin 8}
  (r : Reads X i d)

/-- Number of addresses per child. -/
abbrev _root_.Uniform2752.JoinTails.Reads.n (_ : Reads X i d) : ℕ := (widths i).get d.succ

/-- The selected addresses: the `k`-th of the left child, or of the right child. -/
def _root_.Uniform2752.JoinTails.Reads.seen (r : Reads X i d) (v : r.pool.View) : Fin 2 × Fin r.n → Fin r.pool.count :=
  fun q => if q.1 = 0 then ((r.select v).left.orderEmbOfFin (r.select v).left_size q.2)
    else ((r.select v).right.orderEmbOfFin (r.select v).right_size q.2)

/-- The `LowJoin` of one `Reads`: View `P`, lows = low `pool.width` bits. -/
def _root_.Uniform2752.JoinTails.Reads.lowJoin (r : Reads X i d) : LowJoin (X → BitVec 256) (2 ^ r.pool.width) where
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

/-- The modulus hypothesis of `pair_le`/`tree_low` for `N = 2^w`: from `119 ≤ w`, no numeral
evaluation (`pow_le_pow_right₀`). -/
theorem _root_.Uniform2752.JoinTails.Reads.lowJoin_mod (r : Reads X i d) : 2 ^ 119 ≤ 2 ^ r.pool.width :=
  pow_le_pow_right₀ (by norm_num : 1 ≤ 2) r.pool.wide

theorem _root_.Uniform2752.JoinTails.Reads.lowJoin_card (r : Reads X i d) :
    @Fintype.card r.lowJoin.I r.lowJoin.fI = 2 * r.n := by
  show @Fintype.card (Fin 2 × Fin r.n) _ = 2 * r.n
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem _root_.Uniform2752.JoinTails.Reads.split_fst (r : Reads X i d) (g : X → BitVec 256) :
    (r.pool.split g).1 = r.pool.view g := by
  rw [Pool.split_apply]

/-- Hypothesis (b) is automatic: the selected addresses read only `pool.view`. -/
theorem _root_.Uniform2752.JoinTails.Reads.seen_view (r : Reads X i d) (g : X → BitVec 256) :
    r.lowJoin.seen (r.lowJoin.split g).1 = r.seen (r.pool.view g) := by
  show r.seen (r.pool.split g).1 = _
  rw [Reads.split_fst]

/-- A real value per address (e.g. a packed node) that reduces to the lows modulo `2^w`. -/
def Packed (r : Reads X i d) (val : (X → BitVec 256) → Fin r.pool.count → ℕ) : Prop :=
  ∀ g a, val g a % 2^r.pool.width = (r.pool.low g a).val

/-- The real event: two distinct selected addresses have equal packed values. -/
def _root_.Uniform2752.JoinTails.Reads.realClash (r : Reads X i d) (val : (X → BitVec 256) → Fin r.pool.count → ℕ)
    (g : X → BitVec 256) : Prop :=
  ∃ x y : Fin 2 × Fin r.n, r.seen (r.pool.view g) x ≠ r.seen (r.pool.view g) y ∧
    val g (r.seen (r.pool.view g) y) = val g (r.seen (r.pool.view g) x)

/-- Hypothesis (a), proved from `Packed`: the real clash implies the low clash. -/
theorem _root_.Uniform2752.JoinTails.Reads.realClash_imp (r : Reads X i d) {val} (hp : Packed r val) (g : X → BitVec 256)
    (h : r.realClash val g) : r.lowJoin.clash g := by
  obtain ⟨x, y, hne, heq⟩ := h
  refine ⟨x, y, ?_, ?_⟩
  · show r.seen (r.pool.split g).1 x ≠ r.seen (r.pool.split g).1 y
    rw [Reads.split_fst]
    exact hne
  · show (r.pool.split g).2 (r.seen (r.pool.split g).1 y) = (r.pool.split g).2 (r.seen (r.pool.split g).1 x)
    rw [Reads.split_fst, Pool.split_apply]
    apply Fin.ext
    show (r.pool.low g _).val = (r.pool.low g _).val
    rw [← hp, ← hp, heq]

/-- The real clash of the sites is a `Cover.other`, bounded by the low-clash network bound
(`tree_low` supplies `hother` from the join counts; `LowClash.clash` is over `lowJoin`s). -/
def _root_.Uniform2752.JoinTails.Reads.coverOfLow (sites : Finset Site) (x : (j : sites) → Reads X i j.val.1)
    (val : (j : sites) → (X → BitVec 256) → Fin (x j).pool.count → ℕ)
    (hp : ∀ j, Packed (x j) (val j))
    (hother : pr (clash (M := fun j : sites => 2 ^ (x j).pool.width)
      (fun j : sites => (x j).lowJoin)) ≤ 1 / 2^86)
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨ ∃ j, (x j).realClash (val j) g) :
    Cover i fail :=
  Reads.cover sites x fail (fun g => ∃ j, (x j).realClash (val j) g)
    ((pr_mono (fun g ⟨j, h⟩ => ⟨j, (x j).realClash_imp (hp j) g h⟩)).trans hother) covers

/-- The tree bound for the lowJoins of the sites, `N_j = 2^w_j` kept abstract. -/
theorem _root_.Uniform2752.JoinTails.Reads.tree_of_reads (sites : Finset Site) (x : (j : sites) → Reads X i j.val.1)
    (R C F : Finset sites) (cover : ∀ a, a ∈ R ∨ a ∈ C ∨ a ∈ F)
    (hR : R.card ≤ 1) (hC : C.card ≤ 254) (hF : F.card ≤ 1023)
    (wR : ∀ a ∈ R, Fintype.card (x a).lowJoin.I ≤ 21976)
    (wC : ∀ a ∈ C, Fintype.card (x a).lowJoin.I ≤ 4964)
    (wF : ∀ a ∈ F, Fintype.card (x a).lowJoin.I ≤ 18) :
    pr (clash (M := fun j : sites => 2 ^ (x j).pool.width)
      (fun j : sites => (x j).lowJoin)) ≤ 1 / 2^86 :=
  tree_low (M := fun j : sites => 2 ^ (x j).pool.width) (fun j : sites => (x j).lowJoin)
    (fun j => (x j).lowJoin_mod) R C F cover hR hC hF wR wC wF

end Adapt

section Instances
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3} {d : Fin 8} (r : Reads X i d)

/-- Leaf nodes (`LeafAnswer.node`): the pool width is the leaf width at that layer (120/119/119/120
at HT0..HT3), by `LeafAnswer.split`. -/
theorem packed_leaf (t : Fin 4) (hw : r.pool.width = Alias29.U2752.LeafAnswer.width t) :
    Packed r (fun g a => (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat) := by
  intro g a
  rw [Pool.low_val, hw]
  exact (Alias29.U2752.LeafAnswer.split t _).1

/-- Internal nodes (`PathMerge.parent`, 120 low bits): any pool width `w ≤ 120` (so 119 or 120). -/
theorem packed_parent (hw : r.pool.width ≤ 120) :
    Packed r (fun g a => (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat) := by
  intro g a
  rw [Pool.low_val]
  show (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat % 2 ^ r.pool.width =
    (g (r.pool.addr a)).toNat % 2 ^ r.pool.width
  rw [Alias29.U2752.PathMerge.parent_value]
  set u := g (r.pool.addr a)
  have hd : 2^r.pool.width ∣ 2^120 := pow_dvd_pow 2 hw
  have e : (u.extractLsb' 0 120).toNat = u.toNat % 2^120 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 : (u.toNat % 2^120) % 2^r.pool.width = u.toNat % 2^r.pool.width :=
    Nat.mod_mod_of_dvd _ hd
  have h2 : ((u.extractLsb' 128 64).toNat % 131 * 2^120) % 2^r.pool.width = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hd _)
  beta_reduce
  rw [e, Nat.add_mod, h1, h2, add_zero, Nat.mod_mod]

end Instances
end

#print axioms Reads.lowJoin_mod
#print axioms Reads.lowJoin_card
#print axioms Reads.seen_view
#print axioms Reads.realClash_imp
#print axioms Reads.coverOfLow
#print axioms Reads.tree_of_reads
#print axioms packed_leaf
#print axioms packed_parent

end Uniform2752.LowClash
