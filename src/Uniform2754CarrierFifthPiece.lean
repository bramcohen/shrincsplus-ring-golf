import Uniform2754CarrierFifthFactor

/-! Bind a checked product to its source interval and the two dyadic
scales. The shift grid includes the factorial of the reuse count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset ShiftFiber _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 512

structure Segment (n : ℕ) where
  part : Part n
  lo : ℕ
  hi : ℕ
  left : ℚ
  right : ℚ

namespace Segment
variable {n : ℕ} (s : Segment n)

def containsState (p : Census) :=
  p.centers=s.part.i ∧ s.lo ≤ Moments.demand p ∧ Moments.demand p ≤ s.hi

open scoped Classical

def sources (S : Step) (q : ℕ) :=
  S.source.filter (fun p => s.containsState p ∧ p.load ≤ q)

def price (t d : ℕ) : ℚ :=
  ((s.part.V.coeff (s.part.N-t)).coeff d : ℚ) * (s.right / t.factorial)

def Ready : Prop :=
  0 ≤ s.right ∧ s.left * s.right = (s.part.scale : ℚ) * (33/32) / 2^384 ∧
    min s.hi (n-1-s.part.i) ≤ s.part.N

def Incoming (T : Table) : Prop :=
  ∀ h, s.part.i+h < n → ∀ t ≤ s.part.N,
    (Fourth.output (Fourth.states s.part.i h s.lo s.hi) T).coeff t ≤
      ((s.part.P.coeff t).coeff h : ℚ) * s.left

def Covered (S : Step) (T : Table) : Prop :=
  ∀ p ∈ S.source, T p ≠ 0 → s.containsState p → ∀ t ≤ Moments.demand p, ∀ d, p.load+d < n →
    menuPrice S.last (S.menu p) p.centers t d ≤ s.price t d

theorem piece (S : Step) (Z : Finset Census) (T : Table) (q : ℕ) (hq : q < n)
    (slice : ∀ z, z ∈ Z ↔ z.load=q) (nn : good T)
    (ready : s.Ready) (inp : s.Incoming T) (pay : s.Covered S T) :
    bill S (s.sources S q) Z T ≤ (s.part.cost q : ℚ) * (33/32) / 2^384 := by
  by_cases fit : s.part.i ≤ q
  · have mem (p : Census) (hp : p ∈ s.sources S q) := (mem_filter.mp hp).1
    have group (p : Census) (hp : p ∈ s.sources S q) := (mem_filter.mp hp).2.1
    have shape (p : Census) (hp : p ∈ s.sources S q) :
        p.centers=s.part.i ∧ p.load ≤ q ∧ p.b+p.c+p.d ≤ s.part.N := by
      obtain ⟨_,⟨hc,_,hd⟩,hl⟩ := mem_filter.mp hp
      have lim := ready.2.2
      unfold Census.load at hl
      unfold Moments.demand at hd
      exact ⟨hc,by unfold Census.load; omega,by omega⟩
    refine le_trans (factor_le S _ Z T s.part.i (q-s.part.i) s.part.N
      (by rw [Nat.add_sub_of_le fit]; exact slice) mem
      (by rw [Nat.add_sub_of_le fit]; exact shape) s.price nn ?_) ?_
    · intro p hp live t ht d hd
      exact pay p (mem p hp) live (group p hp) t ht d (by omega)
    rw [Part.cost,if_pos fit,Nat.cast_mul,mul_assoc,mul_div_assoc]
    refine bounded _ _ _ _ _ _ _ _ (fun t => s.left * t.factorial)
      (fun t => s.right / t.factorial) _ (by positivity) ?_ ?_ ?_
    · intro t _
      have pos : (t.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
      rw [mul_assoc,mul_comm (t.factorial : ℚ),div_mul_cancel₀ _ pos,ready.2.1]
    · intro t ht h hh
      obtain ⟨pos,le⟩ := mass_interval _ T nn s.part.i t h s.lo s.hi group
      refine ⟨pos,le.trans ?_⟩
      rw [← mul_assoc,mul_comm _ (t.factorial : ℚ)]
      exact mul_le_mul_of_nonneg_left (inp h (by omega) t ht) (Nat.cast_nonneg _)
    · intro t _ d _ _
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ready.1 (Nat.cast_nonneg _)),le_rfl⟩
  · have empty : s.sources S q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,⟨hc,_⟩,hl⟩ := mem_filter.mp hp
      unfold Census.load at hl
      omega
    simp [bill,empty,Part.cost,fit]

#print axioms piece
end Segment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
