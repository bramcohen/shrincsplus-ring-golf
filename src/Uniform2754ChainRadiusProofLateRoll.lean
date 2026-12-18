import Uniform2754ChainRadiusProofLateCut
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def card (i : Fin 4) (h : ℕ) := supportedAt (J i) (C i) h
def A (i : Fin 4) := card i (top i)
def B (i : Fin 4) := card i (mid i)

theorem roll {q : ℕ} {i : Fin 4} {k : ℕ} (hc : Check q i k) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a = 0) :
    stList (J i) (C i) (f q i) 521 (Draws.ceiling (J i) (C i)) k G =
    G [A i] + G [B i,B i] / 2 := by
  obtain ⟨m,h,h',op,om,t,s⟩ := hc
  obtain ⟨hh,hm,hl⟩ := steps i
  have mt : 0 < mid i := by unfold mid; split <;> decide
  have kt : 0 < k := by omega
  have nk : ¬ k = 0 := by omega
  have nt : ¬ top i = 0 := by omega
  have fst : f q i (top i) k = .split 1 := by
    have a : (k+top i-1)/top i=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,op,nt,a]
  have snd : f q i (mid i) k = .split 2 := by
    have a : (k+mid i-1)/mid i=2 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [f,rule,om,mt.ne',a]
  rw [←menuHeights] at t s
  have x := skip t (g:=G) lim
  have y := skip s (g:=fun l => G (supportedAt (J i) (C i) (mid i) :: l))
    (fun l e => lim _ (by simp;omega))
  rw [hh,stList,if_neg nk,fst]
  simp only [one_mul,h',if_true,sum_range_succ,sum_range_zero,zero_add,
    zero_mul,Nat.sub_zero,List.replicate_zero,List.nil_append,hm,
    Nat.not_le.mpr kt,List.replicate_one]
  rw [stList,if_neg nk,snd]
  simp only [h,if_true,sum_range_succ,sum_range_zero,zero_add,zero_mul,Nat.sub_zero,
    one_mul,List.replicate_zero,List.nil_append,hl,Nat.not_le.mpr kt,Nat.not_le.mpr m,
    List.replicate_one,List.singleton_append,x,y]
  norm_num [A,B,card,Nat.factorial,List.replicate_succ]
  <;> ring

#print axioms roll

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
