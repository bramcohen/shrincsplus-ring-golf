import Uniform2754CarrierEarlySlice

/-! A terminal source has no old marks. At most one extra mark
coordinate can be populated by each of the first two transitions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
open Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem reachable (S : Step) (T : Table) (z : Census) (live : roll S T z ≠ 0) :
    ∃ p ∈ S.source, T p ≠ 0 ∧ ∃ w ∈ S.menu p, ∃ j l, changed S.last w p j l = z := by
  by_contra miss
  apply live
  refine sum_eq_zero fun p hp => ?_
  by_cases h : T p = 0
  · rw [h,zero_mul]
  have zero (w : Block) (hw : w ∈ S.menu p) : lane S.last w p z = 0 := by
    refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
    have ne : changed S.last w p j l ≠ z :=
      fun eq => miss ⟨p,hp,h,w,hw,j,l,eq⟩
    simp [advance,ne]
  have eq := List.map_congr_left (f:=fun w => lane S.last w p z)
    (g:=fun _ => (0 : ℚ)) zero
  simp [entry,eq]

theorem first (S : Step) (T : Table) (last : S.last = true)
    (terminalOnly : ∀ p ∈ S.source, T p ≠ 0 → ∃ i b, p = terminal i b)
    (z : Census) (live : roll S T z ≠ 0) :
    ∃ i a b, z = Census.mk i a b 0 0 := by
  obtain ⟨p,hp,used,w,_,j,l,rfl⟩ := reachable S T z live
  obtain ⟨i,b,rfl⟩ := terminalOnly p hp used
  rw [last]
  simp [changed,terminal]

theorem second (S : Step) (T : Table)
    (prior : ∀ p ∈ S.source, T p ≠ 0 → ∃ i a b, p = Census.mk i a b 0 0)
    (z : Census) (live : roll S T z ≠ 0) :
    ∃ i a b c, z = Census.mk i a b c 0 := by
  obtain ⟨p,hp,used,w,_,j,l,rfl⟩ := reachable S T z live
  obtain ⟨i,a,b,rfl⟩ := prior p hp used
  simp [changed]

#print axioms first
#print axioms second
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
