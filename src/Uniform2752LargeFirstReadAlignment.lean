import Uniform2752LargeFirstReadProducts
import Uniform2752LargeFirstNamedBlock

/-! Counting one fixed naming of the arrivals after summing all
unobserved bits. The 16^(m+1) factor belongs to the prefix pads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Retained
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem sum_three {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (a : A → ℕ) (b : B → ℕ) (d : D → ℕ) :
    (∑ u : A × B × D, a u.1 * (b u.2.1 * d u.2.2)) =
    (∑ i, a i) * ((∑ j, b j) * ∑ k, d k) := by
  simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul]

variable {q n c m : ℕ} {S : Miss} {f : Option (Fin 4)}

def readAlignment (b : Retained.Bits) (x : Samples n S f c m)
    (slot : Fin q → Fin 4) (dirs : Fin q → Retained.Bits)
    (g : Fin c → Fin q) (l : Fin m → Fin q) (w : Retained.Bits) : ℕ :=
  if ∀ i, (x.2.1 i).1.val = slot (l i) then
    (∏ i, readCount b 0 (x.1 i) (dirs (g i))) *
    ((∏ i, readCount b (x.2.1 i).1.val.succ (x.2.1 i).2 (dirs (l i))) *
      forcedReads b f x.2.2 w)
  else 0

theorem alignment_reads (b : Retained.Bits) (x : Samples n S f c m)
    (slot : Fin q → Fin 4) (dirs : Fin q → Retained.Bits)
    (g : Fin c → Fin q) (l : Fin m → Fin q) (w : Retained.Bits) :
    (∑ u : Fill c m,
      let y := completeSamples (f := f) b u x
      alignment y.2.1 slot dirs l (∀ i, (y.1 i).2 = dirs (g i))
        (if f.isSome then forcedMatches f y.2.2 w else 16)) =
    16^(m+1) * readAlignment (f := f) b x slot dirs g l w := by
  by_cases h : ∀ i, (x.2.1 i).1.val = slot (l i)
  · let a := fun u : Fin c → Retained.Bits =>
      if ∀ i, (completeDraw b 0 (u i) (x.1 i)).2 = dirs (g i) then 1 else 0
    let d := fun v : Fin m → Retained.Bits =>
      ∏ i, dirMatches (x.2.1 i).1.val.succ
        (completeDraw b (x.2.1 i).1.val.succ (v i) (x.2.1 i).2) (dirs (l i))
    let e := fun r : Retained.Bits =>
      if f.isSome then forcedMatches f (completeForced b f r x.2.2) w else 16
    refine Eq.trans ?_ ((sum_three a d e).trans ?_)
    · refine sum_congr rfl fun u _ => ?_
      simp only [alignment,completeSamples,propext (iff_true_intro h),and_true,a,d,e,ite_mul,one_mul,zero_mul]
    have ha : (∑ u, a u) = ∏ i, readCount b 0 (x.1 i) (dirs (g i)) :=
      entry_reads b x.1 (fun i => dirs (g i))
    have hd : (∑ v, d v) = 16^m *
        ∏ i, readCount b (x.2.1 i).1.val.succ (x.2.1 i).2 (dirs (l i)) :=
      extra_reads b x.2.1 (fun i => dirs (l i))
    rw [ha,hd,show (∑ r, e r) = _ from forced_reads b f x.2.2 w,readAlignment,if_pos h,pow_succ]
    ac_rfl
  simp only [alignment,completeSamples,readAlignment,h,and_false,if_false,sum_const_zero,mul_zero]

#print axioms alignment_reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
