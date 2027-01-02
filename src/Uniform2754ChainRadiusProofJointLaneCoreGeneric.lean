import Uniform2754ChainRadiusProofJointSparse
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
namespace Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Bands.Cohorts.ChainRim Bands.Cohorts.ChainRim.Adjusted.Tight

theorem whenHigh {c : ℕ} (hc : 6 ≤ c) (n k j : ℕ) :
    sleepy (bare c) n k j = if j=0 then denominator 0 * 2048^n else 0 := by
  induction n generalizing k j with
  | zero => simp [sleepy,bare,hc]
  | succ n ih =>
    rw [sleepy,ih,ih,if_neg (by omega : j+1 ≠ 0),mul_zero,add_zero,pow_succ]
    split <;> ring

def laneCore (n δ h u j : ℕ) :=
  if 6 ≤ u then if j=0 then denominator 0 * 2048^(4*n-h) else 0
  else sleepy (bare u) (n-u-h) (n-u-h-δ) j * 2048^(3*n+u)

def laneLimit (n live : ℕ) :=
  if live ≤ 5 then live else min n (blockLimit live)

theorem digitCore {n b s p D a u : ℕ} (hs : s+b ≤ n) (hp : p+D ≤ b)
    (ha : a ≤ n-s-b) (hu : u ≤ s+p) (d : Fin 4) (l v : Mask) (j : ℕ) :
    dotDigit (neutral n d s 0 b 0 p 0 u) n d b l v D 0 a j =
    integerGroup n d b (laneLimit n (s+p)) l v D j a *
      (D.factorial * (n-s-b).descFactorial a) * laneCore n (b-p-D) (D+a) u j := by
  let z := neutral n d s 0 b 0 p 0 u
  have age : z.ctx.recent = n-b+p-u := by
    change n-u-(n-s-p)+(n-s-b+0-0) = _
    omega
  have dark : z.ctx.dark = n-u := rfl
  have active : z.ctx.active = u := rfl
  have extra : z.ctx.extra = n-s-b := by
    change n-s-p-(b-p)=_
    omega
  have live : z.limit = laneLimit n (s+p) := by
    change laneLimit n (n-(n-s-p)) = _
    rw [show n-(n-s-p)=s+p by omega]
  have nap : tailSleep z D 0 a = n-u-(D+a) := by
    unfold tailSleep
    rw [dark,age]
    omega
  have tag : z.ctx.recent - 0 - a = n-u-(D+a)-(b-p-D) := by rw [age];omega
  unfold z at age dark active extra live nap tag
  rw [dotDigit,extra,live,nap,tag,active,laneCore,
      show 4*n-(D+a+(n-u-(D+a)))=3*n+u by omega,mul_assoc (_ * (_ * _)) _ _]
  split
  · rename_i h6
    rw [whenHigh h6]
    split
    · rw [mul_assoc (denominator 0),←pow_add,show n-u-(D+a)+(3*n+u)=4*n-(D+a) by omega]
    simp
  rfl

def mixCore (n live p δ h : ℕ) (v : Mask) (unit j : ℕ) :=
  ∑ u ∈ range (live+1),
    finalCost HistU16B8N1.catalogue 8 unit live p 0 u (Bands.Cohorts.ChainRim.maskSlot v)
      * laneCore n δ h u j

def rowCore (n b s p D : ℕ) (d : Fin 4) (l v : Mask) (unit : ℕ) :=
  ∑ a ∈ range (n-s-b+1),∑ j ∈ range (D+a+1),
    integerGroup n d b (laneLimit n (s+p)) l v D j a *
     (D.factorial * (n-s-b).descFactorial a) * mixCore n (s+p) p (b-p-D) (D+a) v unit j

theorem collapseCore {n b s p D : ℕ} (hs : s+b ≤ n) (hp : p+D ≤ b)
    (d : Fin 4) (l : Mask) (unit : ℕ) :
    directTable unit n d l s b 0 p 0 true D 0 =
      ∑ v : Mask, rowCore n b s p D d l v unit := by
  have ex (u : ℕ) : (neutral n d s 0 b 0 p 0 u).ctx.extra = n-s-b := by
    change n-s-p-(b-p)=_
    omega
  refine sum_congr rfl fun v _ => ?_
  rw [←sum_subset (range_mono (show s+p+1 ≤ n+1 by omega)) (by
    intro u _ hu
    rw [mem_range] at hu
    simp [directRank,show ¬u ≤ s+p by omega])]
  simp only [directRow,ex,mul_sum,rowCore,mixCore]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+a+1 ≤ n+1 by omega)) ?_).symm ?_
  · intro j _ hj
    rw [mem_range] at hj
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [digitCore hs hp (by omega) (by omega),narrowGroup _ _ _ _ _ _ _ _ _ (by omega),
      zero_mul,zero_mul,mul_zero]
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  rw [digitCore hs hp (by omega) (by omega)]
  simp only [directRank,if_true,if_pos (show u ≤ s+p by omega),Nat.sub_zero]
  ring
#print axioms whenHigh
#print axioms collapseCore
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
