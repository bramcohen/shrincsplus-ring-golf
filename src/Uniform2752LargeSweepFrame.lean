import Uniform2752LargeSweepProcess
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- The relative-coordinate band of an ordinary destination is
disjoint from all short successors in the same nine-turn frame. -/
theorem frame_miss {base src dst x z m : ℕ}
    (hs : src % 2049 = (base + 1024 + x) % 2049)
    (hd : dst % 2049 = (base * 2^(m+1) + z) % 2049)
    (low : 1024 ≤ z) (high : z ≤ 1536)
    (short : m+1 ≤ 9) (smallX : x ≤ 2^(9-(m+1))) :
    ¬ (fiber src (m+1) dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small (m+1) b
  have span : x * 2^(m+1) ≤ 512 := by
    apply (Nat.mul_le_mul_right _ smallX).trans
    rw [← pow_add,Nat.sub_add_cancel short]
    decide
  have power : 2^(m+1) ≤ 512 := Nat.pow_le_pow_right (by decide) short
  have half : 2^m ≤ 256 := Nat.pow_le_pow_right (by decide) (show m ≤ 8 by omega)
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have srcEq : (src * 2^(m+1) + encode (m+1) b) % 2049 =
      ((base+1024+x) * 2^(m+1) + encode (m+1) b) % 2049 := by
    rw [Nat.add_mod,Nat.mul_mod,hs,← Nat.mul_mod,← Nat.add_mod]
  have step : ((base+1024+x) * 2^(m+1) + encode (m+1) b + 2^m) =
      base * 2^(m+1) + x * 2^(m+1) + encode (m+1) b + 2049 * 2^m := by
    rw [pow_succ]
    ring
  rw [srcEq] at edge
  have same : (base * 2^(m+1) + (x * 2^(m+1) + encode (m+1) b)) % 2049 =
      (base * 2^(m+1) + (z+2^m)) % 2049 := by
    rw [← add_assoc,← add_assoc,← Nat.add_mul_mod_self_left _ 2049 (2^m),← step]
    have alt := congrArg (fun t => t % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
  have neq : x * 2^(m+1) + encode (m+1) b ≡ z+2^m [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (base * 2^(m+1)) same
  change (x * 2^(m+1) + encode (m+1) b) % 2049 = (z+2^m) % 2049 at neq
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at neq
  omega
/-- Source coordinates relative to the common start of a frame of
at most nine turns. -/
def Leg.sameFrame (d : Leg) : Prop :=
  ∃ base x z, d.src % 2049 = (base + 1024 + x) % 2049 ∧
    d.dst % 2049 = (base * 2^(d.start-d.finish) + z) % 2049 ∧
    1024 ≤ z ∧ z ≤ 1536 ∧ d.start-d.finish ≤ 9 ∧ x ≤ 2^(9-(d.start-d.finish))

theorem Leg.miss (d : Leg) (h : d.sameFrame) : d.delta = 0 := by
  by_contra ne
  obtain ⟨l,_,hit⟩ := d.support ne
  obtain ⟨base,x,z,src,dst,lo,hi,short,bd⟩ := h
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show d.start-d.finish ≠ 0 by omega)
  rw [eq] at dst short bd hit
  exact frame_miss src dst lo hi short bd hit

theorem Leg.earlier (d : Leg) (i j : ℕ)
    (latest : d.start ≤ j+9) (near : d.start ≤ i+9 → d.sameFrame)
    (ne : d.delta ≠ 0) : i < j ∧ i+10 ≤ d.start := by
  have far : ¬ d.start ≤ i+9 := fun h => ne (d.miss (near h))
  omega

theorem Leg.nonzero_of_reachable (d : Leg) (h : d.reachable) : d.delta ≠ 0 := by
  obtain ⟨live,hi,f⟩ := h
  have sm : d.start-d.finish ≤ 10 := by omega
  have p : 2 ≤ 2^(11-(d.start-d.finish)) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 11-(d.start-d.finish) by omega)
  rw [delta,if_pos (show d.live from live),lagExtra,if_pos ⟨sm,f⟩]
  have pos : 0 < 2^(11-(d.start-d.finish))-1 := by omega
  exact ne_of_gt (by positivity)

theorem frame_order {X : Type} (kind : X → SlotKind) (d : X → X → Leg)
    (timed : ∀ x y, (kind y).timed (d x y).start)
    (near : ∀ x y t, kind x = .early t → (kind y).ordinary →
      (d x y).live → (d x y).start ≤ t.val+9 → (d x y).sameFrame) :
    ∀ x y, (kind x).source ∧ (d x y).reachable → (kind x).index < (kind y).index := by
  rintro x y ⟨src,h⟩
  have time := timed x y
  cases eq : kind x with
  | arrival s => simp [eq,SlotKind.source] at src
  | late s => simp [eq,SlotKind.source] at src
  | early t =>
    have far (ord : (kind y).ordinary) : t.val+10 ≤ (d x y).start := by
      have miss : ¬ (d x y).start ≤ t.val+9 := fun short =>
        (d x y).nonzero_of_reachable h ((d x y).miss (near x y t eq ord h.1 short))
      omega
    cases ey : kind y with
    | late s => simp only [SlotKind.index]; omega
    | early a =>
      have := far (by simp [ey,SlotKind.ordinary])
      simp only [ey,SlotKind.timed,SlotKind.index] at time ⊢
      omega
    | arrival s =>
      have := far (by simp [ey,SlotKind.ordinary])
      simp only [ey,SlotKind.timed,SlotKind.index] at time ⊢
      omega

#print axioms frame_order
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
