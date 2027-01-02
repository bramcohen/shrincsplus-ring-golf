import Uniform2752LargeSweepProcess
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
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
end
noncomputable section
set_option autoImplicit false
open Finset
/-- Shifting the source by one handles both neighboring exits.
The extra unit in x covers the upper neighbor. -/
theorem exit_miss {base src dst x z n : ℕ}
    (hs : (src+1) % 2049 = (base+x) % 2049)
    (hd : dst % 2049 = (base * 2^n + z) % 2049)
    (low : 1024 ≤ z) (high : z ≤ 1536)
    (short : n ≤ 9) (smallX : x ≤ 2^(9-n)+1) :
    ¬ (fiber src n dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small n b
  have span : x * 2^n ≤ 512 + 2^n := by
    apply (Nat.mul_le_mul_right _ smallX).trans
    rw [add_mul,one_mul,← pow_add,Nat.sub_add_cancel short]
    exact le_rfl
  have power : 2^n ≤ 512 := Nat.pow_le_pow_right (by decide) short
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have same : (base * 2^n + (x * 2^n + encode n b)) % 2049 =
      (base * 2^n + (z + 2^n)) % 2049 := by
    rw [← add_assoc,← add_assoc,← add_mul,Nat.add_mod,Nat.mul_mod,← hs,
      ← Nat.mul_mod,← Nat.add_mod,add_mul,one_mul,add_right_comm]
    have alt := congrArg (fun t => t % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
  have eq : x * 2^n + encode n b ≡ z+2^n [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (base * 2^n) same
  change (x * 2^n + encode n b) % 2049 = (z+2^n) % 2049 at eq
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

def Leg.exitFrame (d : Leg) : Prop :=
  ∃ base x z, (d.src+1) % 2049 = (base+x) % 2049 ∧
    d.dst % 2049 = (base * 2^(d.start-d.finish) + z) % 2049 ∧
    1024 ≤ z ∧ z ≤ 1536 ∧ x ≤ 2^(9-(d.start-d.finish))+1

theorem exit_lag (d : Leg) (frame : d.start-d.finish ≤ 9 → d.exitFrame)
    (ne : d.delta ≠ 0) : d.start-d.finish = 10 := by
  obtain ⟨_,hi,hit⟩ := d.support ne
  by_cases short : d.start-d.finish ≤ 9
  · obtain ⟨base,x,z,src,dst,lo,up,bd⟩ := frame short
    exact (exit_miss src dst lo up short bd hit).elim
  · omega

theorem exit_extra (d : Leg) (frame : d.start-d.finish ≤ 9 → d.exitFrame) :
    d.delta ≤ if d.start-d.finish = 10 then 1/2048 else 0 := by
  by_cases ne : d.delta = 0
  · rw [ne]
    split <;> norm_num
  have eq := exit_lag d frame ne
  obtain ⟨live,_,hit⟩ := d.support ne
  rw [Leg.delta,if_pos (show d.live from live),lagExtra,
    if_pos ⟨by omega,hit⟩,eq,if_pos rfl]
  norm_num
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
