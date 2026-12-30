import ReaderMeasureMatch2752

/-! The true-chain guard is decided before the actual secret column.
ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure.Factory
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Uniform2752.Reader.PlaceLayers
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 33000
set_option exponentiation.threshold 550
attribute [local irreducible] allTrees total Bank.book unpackCoefficients

variable {D : Finset Query} {coin : Draw} {V : Type} (f : Factory D coin V)

theorem chain_domain (u : Snapshot D coin) (j : Column) (d : D)
    (k : ℕ) (hk : k < total) (hq : cls d.val = some k) :
    (u.moved f.policy.hb d).val ∈ f.domain u j ↔ d.val ≠ (allSched 0).d0 k := by
  let r := f.service u
  let z := u.data f.policy.hb r.visits
  have dom (q : Query) (h : cls q = some k) : z.domain.chain q := by
    change (cls q).isSome = true
    rw [h] <;> rfl
  exact z.moved_free_at r.sites r.options r.opening 0 (u.reference f.policy.hb)
    (secret j) k hk dom (u.actual f.policy.hb r.visits k) d.val hq

theorem chain_send (i : f.direct.Index) (d : D)
    (k : ℕ) (hk : k < total) (hq : cls d.val = some k)
    (unused : ¬ f.policy.guard.foot i.1.2.2 d)
    (fixes : f.address (f.takeRecord i.1) d = (f.takeRecord i.1).moved f.policy.hb d) :
    f.placement.send i d = some ((f.takeRecord i.1).moved f.policy.hb d).val := by
  have ne : d.val ≠ (allSched 0).d0 k :=
    fun e => unused (.inl (.inr ⟨k,hk,e.symm⟩))
  exact (f.sent (f.takeRecord i.1) i.2.1 d _).mpr
    ⟨if_neg unused,(f.chain_domain _ _ d k hk hq).mpr ne,congrArg Subtype.val fixes⟩

#print axioms chain_domain
#print axioms chain_send
end
end Uniform2752.Reader.Prep.Measure.Factory
