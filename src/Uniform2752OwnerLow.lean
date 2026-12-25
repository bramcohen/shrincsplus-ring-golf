import Uniform2752LowClashAdapt
import FreshRetryRows

/-! Draft, not built. The collision event of `Uniform2752.FreshRetry.owner_loss` through the
low-bit route: one `LowJoin` of the owner row (HT0), at most `21976` selected addresses, modulus
`N ≥ 2^119`. Bound `21976^2 / 2^119 < 2^-90 ≤ 2^-80`. `N` stays abstract; no numeral `2^119` is
ever evaluated by the kernel (`norm_num` only on the real-number inequality).

`Reads.lowJoin` of `LowClashAdapt` covers only `Reads X i d` with `i : Fin 3` (lower trees). The
owner join has no `Fixed i d` selector, so it gets its own record `OwnerReads`: a `Pool` (width
`≥ 119`; `120` for the HT0 leaf), at most `21976` selected addresses chosen from the View alone. -/

namespace Uniform2752.OwnerLow
open ShrincsGolfCandidate.Match Uniform2752.LowClash
open Uniform2752.FreshRetry
open Uniform2753.CountScreen.Rates (loss)
set_option autoImplicit false
noncomputable section
open scoped Classical

/-- One low join with at most `21976` selected addresses clashes with probability `≤ 2^-80`. -/
theorem single_low {Ω : Type} [Fintype Ω] {N : ℕ} (j : LowJoin Ω N) (hN : 2 ^ 119 ≤ N)
    (hI : Fintype.card j.I ≤ 21976) : pr j.clash ≤ 1 / 2 ^ 80 := by
  have h := network_low_le (J := Unit) (M := fun _ => N) (fun _ => j) (fun _ => hN)
    (fun _ => 21976) (fun _ => hI)
  refine (pr_mono (fun o ho => (⟨(), ho⟩ : Uniform2752.LowClash.clash (fun _ : Unit => j) o))).trans
    (h.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  norm_num

/-- `owner_loss` with the collision event the low clash of one join of the owner row. -/
theorem owner_loss_low {Ω : Type} [Fintype Ω] {N u : ℕ} (j : LowJoin Ω N) (hN : 2 ^ 119 ≤ N)
    (hI : Fintype.card j.I ≤ 21976) (short owner : Ω → Prop)
    (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ ω, short ω → owner ω ∨ j.clash ω)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u) :
    pr short ≤ (loss 0 : ℝ) :=
  Uniform2752.FreshRetry.owner_loss short owner j.clash width covers hs (single_low j hN hI)

/-- The owner join: a reserved pool of the common answer table, and at most `21976` selected
addresses, chosen from the View (everything outside the pool and the high bits of the pool). -/
structure OwnerReads (X : Type) where
  pool : Uniform2752.Pool X
  n : ℕ
  small : n ≤ 21976
  sel : pool.View → Fin n → Fin pool.count

section Owner
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The `LowJoin` of the owner join, row 0: View `pool.View`, lows = the low `pool.width` bits. -/
def _root_.Uniform2752.OwnerLow.OwnerReads.lowJoin (r : Uniform2752.OwnerLow.OwnerReads X) :
    LowJoin (X → BitVec 256) (2 ^ r.pool.width) where
  γ := Fin r.pool.count
  P := r.pool.View
  I := Fin r.n
  fγ := inferInstance
  dγ := inferInstance
  fP := inferInstance
  nP := ⟨(r.pool.split (fun _ => 0)).1⟩
  fI := inferInstance
  split := r.pool.split
  seen := r.sel

theorem _root_.Uniform2752.OwnerLow.OwnerReads.lowJoin_mod (r : Uniform2752.OwnerLow.OwnerReads X) :
    2 ^ 119 ≤ 2 ^ r.pool.width :=
  r.pool.range_le

theorem _root_.Uniform2752.OwnerLow.OwnerReads.lowJoin_card (r : Uniform2752.OwnerLow.OwnerReads X) :
    @Fintype.card r.lowJoin.I r.lowJoin.fI ≤ 21976 := by
  show @Fintype.card (Fin r.n) _ ≤ 21976
  rw [Fintype.card_fin]
  exact r.small

/-- A real value per address (e.g. a packed leaf) that reduces to the lows modulo `2^w`. -/
def Packed (r : Uniform2752.OwnerLow.OwnerReads X)
    (val : (X → BitVec 256) → Fin r.pool.count → ℕ) : Prop :=
  ∀ g a, val g a % 2 ^ r.pool.width = (r.pool.low g a).val

/-- The real event: two distinct selected addresses have equal packed values. -/
def _root_.Uniform2752.OwnerLow.OwnerReads.realClash (r : Uniform2752.OwnerLow.OwnerReads X)
    (val : (X → BitVec 256) → Fin r.pool.count → ℕ) (g : X → BitVec 256) : Prop :=
  ∃ x y : Fin r.n, r.sel (r.pool.view g) x ≠ r.sel (r.pool.view g) y ∧
    val g (r.sel (r.pool.view g) y) = val g (r.sel (r.pool.view g) x)

/-- The real clash implies the low clash. -/
theorem _root_.Uniform2752.OwnerLow.OwnerReads.realClash_imp
    (r : Uniform2752.OwnerLow.OwnerReads X) {val : (X → BitVec 256) → Fin r.pool.count → ℕ}
    (hp : Packed r val) (g : X → BitVec 256) (h : r.realClash val g) : r.lowJoin.clash g := by
  obtain ⟨x, y, hne, heq⟩ := h
  refine ⟨x, y, ?_, ?_⟩
  · show r.sel (r.pool.split g).1 x ≠ r.sel (r.pool.split g).1 y
    rw [Uniform2752.Pool.split_apply]
    exact hne
  · show (r.pool.split g).2 (r.sel (r.pool.split g).1 y) = (r.pool.split g).2 (r.sel (r.pool.split g).1 x)
    rw [Uniform2752.Pool.split_apply]
    apply Fin.ext
    show (r.pool.low g _).val = (r.pool.low g _).val
    rw [← hp, ← hp, heq]

/-- Leaf nodes of layer `t`; for the owner row `t = 0`, width `120` (`LeafAnswer.widths`). -/
theorem packed_leaf (r : Uniform2752.OwnerLow.OwnerReads X) (t : Fin 4)
    (hw : r.pool.width = Alias29.U2752.LeafAnswer.width t) :
    Packed r (fun g a => (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat) := by
  intro g a
  rw [Uniform2752.Pool.low_val, hw]
  exact (Alias29.U2752.LeafAnswer.split t _).1

/-- The consumer: the 2^-80 premise of `owner_loss` closed by the low route, for any packed value
whose real clash covers the failure outside the owner shortage. -/
theorem owner_loss_real (r : Uniform2752.OwnerLow.OwnerReads X)
    (val : (X → BitVec 256) → Fin r.pool.count → ℕ) (hp : Packed r val) {u : ℕ}
    (short owner : (X → BitVec 256) → Prop) (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ g, short g → owner g ∨ r.realClash val g)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u) :
    pr short ≤ (loss 0 : ℝ) :=
  owner_loss_low r.lowJoin r.lowJoin_mod r.lowJoin_card short owner width
    (fun g hg => (covers g hg).imp_right (r.realClash_imp hp g)) hs

/-- The same with the HT0 leaf nodes (`packed_leaf 0`) as the real values. -/
theorem owner_loss_leaf (r : Uniform2752.OwnerLow.OwnerReads X)
    (hw : r.pool.width = Alias29.U2752.LeafAnswer.width 0) {u : ℕ}
    (short owner : (X → BitVec 256) → Prop) (width : u = 16 ∨ u = 32 ∨ u = 64)
    (covers : ∀ g, short g → owner g ∨
      r.realClash (fun g a => (Alias29.U2752.LeafAnswer.node 0 (g (r.pool.addr a))).toNat) g)
    (hs : pr owner ≤ Uniform2754.Shortage.bill u) :
    pr short ≤ (loss 0 : ℝ) :=
  owner_loss_real r _ (packed_leaf r 0 hw) short owner width covers hs

end Owner
end

#print axioms Uniform2752.OwnerLow.single_low
#print axioms Uniform2752.OwnerLow.owner_loss_low
#print axioms Uniform2752.OwnerLow.OwnerReads.lowJoin_mod
#print axioms Uniform2752.OwnerLow.OwnerReads.lowJoin_card
#print axioms Uniform2752.OwnerLow.OwnerReads.realClash_imp
#print axioms Uniform2752.OwnerLow.packed_leaf
#print axioms Uniform2752.OwnerLow.owner_loss_real
#print axioms Uniform2752.OwnerLow.owner_loss_leaf

end Uniform2752.OwnerLow
