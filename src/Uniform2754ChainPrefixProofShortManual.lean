import Uniform2754ChainPrefixProofShortSlot
import Uniform2754ChainPrefixProofShortMenu
import Alias29ContactsPairRankEval
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def perBand (a : Bool) :=
  if a then shortOff b c t R 2 + shortOff b c t R 3
  else shortOff b c t R 0 + shortOff b c t R 1

def asked (d : Masks.Mask) (i : Fin 4) :=
  if d i then 128*radix b.val * (16*radix b.val+shortOff b c t R i)
  else 2

def manual (d : Masks.Mask) :=
  (p true).descFactorial (roleCount d true) * (p false).descFactorial (roleCount d false) *
    (cutCenter b c t R ^ k *
      (perBand b c t R true ^ (p true-roleCount d true) *
        perBand b c t R false ^ (p false-roleCount d false))) *
    (asked b c t R d 0*(asked b c t R d 1*(asked b c t R d 2*asked b c t R d 3)))

theorem scope (d : Mask) (i : Bool) (hd : fits c d) : ∀ j ∈ needMask i d, j.val ≤ c := by
  intro j hj
  have h := (mem_filter.mp hj).2
  split at h
  · omega
  have q := hd _ h
  simp only at q
  omega

theorem manualShort (hb : 2 ≤ b.val) (h : ∀ i,t i≤cap b.val+1)
    (hm : ∀ j ∈ m, j.val ≤ c) :
    groupedTerm b c u k p m t R = manual b c k p t R (masksEquiv m) := by
  have y (i : Fin 4) : (∑ x, item b c u m t R i x) = asked b c t R (masksEquiv m) i := by
    rw [itemSum b c u m t R h i (hm i) (by omega)]
    have e : ¬ (i.val < starts u b.val) := by unfold starts;split_ifs <;> omega
    simp [asked,masksEquiv,e,shortOffEq b c t R h]
  have z (a : Bool) : charges b c t R a = perBand b c t R a := by
    simp only [charges,perBand,shortOffEq b c t R h]
  simp only [groupedTerm,fees,room,roleCountEq,y,shortMenu b c u t R _ hb,centerAmount b c u t R h,z,
    Fintype.prod_bool,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,manual]
  rfl

#print axioms manualShort
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
