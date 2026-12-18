import Uniform2754OrdinaryHistoryNamed

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Early
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

private theorem next_lt {u : ℕ} {x : Site} (h : x.val < u) (b : Bool) :
    (step x b).val < u * 2 := by
  apply lt_of_le_of_lt (Nat.mod_le _ 2049)
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem site_lt (k : Fin 3) (x : Ticket) (j : ℕ) :
    ((Event.path k x).site j).val < Event.width k * 2^j := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    exact (Event.owner k x).isLt
  | succ j ih =>
    rw [Path.follows, pow_succ, ← mul_assoc]
    exact next_lt ih _

private theorem impossible (s y : Site) (b : Bool) (hs : s.val < 512) (hy : y.val < 1024) :
    ¬ Geometry.same (Geometry.orient b s.val y.val 1) (1024+1) := by
  have gap (d : ℤ) (lo : -1024 < d) (hi : d < 1025) : ¬ Geometry.same d (1024+1) := by
    unfold Geometry.same
    intro he
    have e := Int.emod_add_mul_ediv d 2049
    rw [he] at e
    omega
  apply gap <;> cases b <;> norm_num [Geometry.orient, Geometry.size] <;> omega

theorem noPins {j n : ℕ} (k : Fin 3) (hj : k.val + j ≤ 4) (a : Bucket n) (r : Ticket) (v : Names n) :
    ¬ pins j k a r v := by
  intro h
  have ht : Event.width k * 2^j ≤ 256 := by
    unfold Event.width
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have hs : (Sibling (Event.path k r) j).val < 512 :=
    next_lt (lt_of_lt_of_le (site_lt k r j) ht) _
  have hy : ((Event.path k (a (v.2 1))).site (j+1+1)).val < 1024 := by
    apply lt_of_lt_of_le (site_lt _ _ _)
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    omega
  exact impossible _ _ (!(Event.path k r).dir j) hs hy h.2.2.1.2.2

theorem noShape {j n : ℕ} (k : Fin 3) (hj : k.val + j ≤ 4) (a : Bucket n) (r : Ticket) :
    ¬ shape j 3 k n a r := by
  intro h
  obtain ⟨v,hv⟩ := named h
  exact noPins k hj a r v hv

theorem cost_zero {j : ℕ} (k : Fin 3) (hj : k.val + j ≤ 4) (n : ℕ) :
    occurrenceCost (shape j 3) k n = 0 := by
  simp [occurrenceCost, Masks.ind, noShape k hj, avg]

theorem pin_zero {j n : ℕ} (k : Fin 3) (hj : k.val + j ≤ 4) (v : Names n) :
    pinCost j k v = 0 := by
  simp [pinCost, Masks.ind, noPins k hj, avg]

#print axioms noShape
#print axioms cost_zero
#print axioms pin_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Early
