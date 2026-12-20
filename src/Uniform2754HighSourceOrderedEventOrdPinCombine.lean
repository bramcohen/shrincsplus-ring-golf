import Uniform2754HighSourceOrderedEventOrdPinPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
open Finset
set_option maxRecDepth 4000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

/-- Operands are checked at every output. A zero result signals
a failed size check or an invalid operand. -/
def combine (keep bump limit x y k : ℕ) :=
  let p := (((x*y*k) >>> 256) &&& keep) + bump
  if x == 0 || y == 0 || (p &&& limit) != p then 0 else p

def Small (x : ℕ) := ∀ i ≤ 63, field x i ≤ 2^192

theorem combine_valid {keep bump limit x y k : ℕ} (hv : combine keep bump limit x y k ≠ 0)
    (hl : Small limit) :
    x ≠ 0 ∧ y ≠ 0 ∧ Small (combine keep bump limit x y k) := by
  simp only [combine] at hv ⊢
  split at hv
  · contradiction
  · rename_i h
    rw [if_neg h]
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,not_or,not_not] at h
    exact ⟨h.1.1,h.1.2,fun i hi => field_bound h.2 (hl i hi)⟩

theorem mul_bounds {x y i : ℕ} (hx : Small x) (hy : Small y) (hi : i ≤ 63) :
    ∑ j ∈ range (i+1), field x j * field y (i-j) ≤ field (x*y) i ∧
      field (x*y) i ≤ 2^392 := by
  have h : (i+1)*2^192*(2^192+1) ≤ 2^392 := by omega
  have hc := convolution_bounds (r:=base) (x:=x) (y:=y) (n:=i)
    (by decide) (fun j hj => hx j (hj.trans hi)) (fun j hj => hy j (hj.trans hi))
    (h.trans_lt (by decide))
  exact ⟨hc.1,hc.2.trans h⟩

theorem three_lower {x y k i : ℕ} (hx : Small x) (hy : Small y) (hk : Small k) (hi : i ≤ 63) :
    ∑ j ∈ range (i+1), field k j * field (x*y) (i-j) ≤ field (x*y*k) i := by
  rw [mul_comm (x*y)]
  exact (convolution_bounds (r:=base) (x:=k) (y:=x*y) (n:=i)
    (by decide) (fun j hj => hk j (hj.trans hi))
    (fun j hj => (mul_bounds hx hy (hj.trans hi)).2)
    (by unfold base; omega)).1


theorem rounded {keep bump limit x y k i : ℕ}
    (hv : combine keep bump limit x y k ≠ 0)
    (hm : field keep i = 2^352-1) (hb : field bump i = 1) :
    field (x*y*k) i ≤ field (combine keep bump limit x y k) i * 2^256 := by
  simp only [combine] at hv ⊢
  split at hv
  · contradiction
  · rename_i h
    rw [if_neg h]
    have hs : field (((x*y*k) >>> 256) &&& keep) i + field bump i + 2 < base := by
      rw [field_kept _ _ _ hm,hb]
      have hu : field (x*y*k) i < base := Nat.mod_lt _ (by decide : 0 < base)
      unfold base at *
      omega
    have ha := add_lower (by decide : 0 < base) hs
    change field _ _ + field _ _ ≤ field _ _ at ha
    rw [field_kept _ _ _ hm,hb] at ha
    omega

#print axioms three_lower
#print axioms rounded
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.Packed
