import Uniform2754CarrierEarlySupport

/-! On the two sparse dates the center subtotal can be checked on
a line or a triangle, before any grouping by demand is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
open Finset
noncomputable section
set_option maxHeartbeats 1800000

def triangle (T : Table) (i h : ℕ) :=
  ∑ a ∈ range (h+1), ∑ b ∈ range (h-a+1), T ⟨i,a,b,h-a-b,0⟩

def line (T : Table) (i h : ℕ) := ∑ a ∈ range (h+1), T ⟨i,a,h-a,0,0⟩

theorem triangle_eq (Z : Finset Census) (T : Table) (q i : ℕ) (hi : i ≤ q)
    (slice : ∀ z, z ∈ Z ↔ z.load=q)
    (prior : ∀ z, T z ≠ 0 → ∃ i a b c, z = Census.mk i a b c 0) :
    (∑ z ∈ Z.filter (fun z => z.centers=i), T z) = triangle T i (q-i) := by
  let Y := Z.filter (fun z => z.centers=i)
  let h := q-i
  trans ∑ z ∈ Y, ∑ a ∈ range (h+1), ∑ b ∈ range (h-a+1),
      if z=Census.mk i a b (h-a-b) 0 then T z else 0
  · refine sum_congr rfl fun z hz => ?_
    by_cases live : T z = 0
    · simp [live]
    obtain ⟨j,a,b,c,rfl⟩ := prior z live
    obtain ⟨hz',hc⟩ := mem_filter.mp hz
    have eq := (slice _).mp hz'
    change j=i at hc
    subst j
    change i+a+b+c+0=q at eq
    have hab : a+b+c=h := by unfold h; omega
    rw [sum_eq_single_of_mem a (mem_range.mpr (by omega)),
      sum_eq_single_of_mem b (mem_range.mpr (by omega)),if_pos (by congr 1; omega)]
    · intro y _ ne
      simp [Ne.symm ne]
    · intro x _ ne
      simp [Ne.symm ne]
  · rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    have mem : Census.mk i a b (h-a-b) 0 ∈ Y := by
      refine mem_filter.mpr ⟨(slice _).mpr ?_,rfl⟩
      simp only [mem_range] at ha hb
      change i+a+b+(h-a-b)+0=q
      unfold h at *
      omega
    rw [sum_ite_eq',if_pos mem]

theorem line_eq (T : Table) (i h : ℕ)
    (prior : ∀ z, T z ≠ 0 → ∃ i a b, z = Census.mk i a b 0 0) :
    triangle T i h = line T i h := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (h-a) (mem_range.mpr (by omega)),Nat.sub_self]
  intro b hb ne
  by_contra live
  obtain ⟨k,x,y,e⟩ := prior _ live
  simp only [mem_range] at hb
  simp only [Census.mk.injEq] at e
  omega

#print axioms triangle_eq
#print axioms line_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Early
