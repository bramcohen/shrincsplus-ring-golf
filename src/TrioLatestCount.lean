import TrioLatestAtom
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace Window.Latest
def face (n : ℕ) := if n=0 then (1:ℚ) else 0
def fee (g : Gaps) : ℚ :=
  (343 + 57*(face g.2.1.val + face g.2.2.val + face (slack g)))/512

def triangle := ((range 15) ×ˢ (range 15)).filter fun x => x.1+x.2≤14
theorem triangleCount : triangle.card=120 := by decide +kernel

theorem faceBound (f : Gaps → ℕ)
    (inj : ∀ x y : Valid, f x.val=0 → f y.val=0 →
      x.val.1=y.val.1 → x.val.2.1.val+x.val.2.2.val=y.val.2.1.val+y.val.2.2.val → x=y)
    (free : ∀ x : Valid, f x.val=0 → x.val.1.val + x.val.2.1.val+x.val.2.2.val ≤14)
    :
    (∑ g : Valid, face (f g.val)) ≤ 120 := by
  simp only [face,sum_boole]
  have L : (univ.filter (fun g : Valid => f g.val=0)).card ≤ triangle.card := by
    apply card_le_card_of_injOn (fun g => (g.val.1.val,g.val.2.1.val+g.val.2.2.val))
    · intro x hx
      have e := free x (mem_filter.mp hx).2
      simp only [mem_coe,triangle,mem_filter,mem_product,mem_range]
      omega
    · intro x hx y hy eq
      exact inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
        (Fin.ext (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  rw [triangleCount] at L
  exact_mod_cast L

theorem faceA : (∑ g : Valid, face g.val.2.1.val) ≤ 120 := by
  apply faceBound (fun g => g.2.1.val)
  · intro x y a b c d
    exact Subtype.ext (Prod.ext c (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · intro x _
    have h := x.property
    unfold validGap latePoint midPoint checkpoints at h
    omega
theorem faceB : (∑ g : Valid, face g.val.2.2.val) ≤ 120 := by
  apply faceBound (fun g => g.2.2.val)
  · intro x y a b c d
    exact Subtype.ext (Prod.ext c (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · intro x _
    have h := x.property
    unfold validGap latePoint midPoint checkpoints at h
    omega

theorem faceC : (∑ g : Valid, face (slack g.val)) ≤ 120 := by
  simp only [face,sum_boole]
  have L : (univ.filter (fun g : Valid => slack g.val=0)).card ≤ triangle.card := by
    apply card_le_card_of_injOn (fun g => (g.val.1.val,g.val.2.1.val))
    · intro x hx
      have h := x.property
      unfold validGap latePoint midPoint checkpoints at h
      simp only [mem_coe,triangle,mem_filter,mem_product,mem_range]
      omega
    · intro x hx y hy eq
      have a := x.property
      have b := y.property
      have c := (mem_filter.mp hx).2
      have d := (mem_filter.mp hy).2
      unfold slack at c d
      unfold validGap at a b
      unfold latePoint midPoint checkpoints at a b c d
      simp only [Prod.mk.injEq] at eq
      exact Subtype.ext (Prod.ext (Fin.ext eq.1) (Prod.ext (Fin.ext eq.2) (Fin.ext (by omega))))
  rw [triangleCount] at L
  exact_mod_cast L

theorem feeTotal : (∑ g : Valid, fee g.val) ≤ 496 := by
  simp only [fee,←sum_div,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have c : (Fintype.card Valid:ℚ)≤680 := by exact_mod_cast countGaps
  linarith only [c,faceA,faceB,faceC]

theorem singleCost (g : Gaps) :
    (size g.2.1.val:ℚ)*size g.2.2.val*size (slack g) ≤ fee g * (2^slots g : ℚ)^4 := by
  generalize h : g.2.1.val = a
  generalize k : g.2.2.val = b
  generalize l : slack g = c
  rw [fee,slots,h,k,l]
  have s (n : ℕ) : min n 1 = if n=0 then 0 else 1 := by split <;> omega
  simp only [s,face,size]
  split_ifs <;> norm_num
#print axioms feeTotal
#print axioms singleCost
end Window.Latest
end
end Short2755.Primary.TrioCross
