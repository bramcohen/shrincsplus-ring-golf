import TrioRank
namespace Short2755.Primary.Trio.Hazard
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

-- Zero target. The helper starts at one of the other 15 origins.
-- Concatenate its origin and the first 9 bits into a uniform integer 512..8191.
abbrev Labels := Fin 7680
def raw (x : Labels) := x.val + 512
def parent8 (x : Labels) := raw x / 4 % 2049
def parent9 (x : Labels) := raw x / 2 % 2049
def earlier := univ.filter (fun x : Labels => (parent8 x=1024 ∧ raw x / 2 % 2=1) ∨ parent8 x=1025)
def enter := univ.filter (fun x : Labels => parent9 x=1024 ∧ raw x % 2=1)
def fresh := univ \ earlier

theorem firstSeven (x : Labels) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 7) :
    1 ≤ raw x / 2^(10-j) ∧ raw x / 2^(10-j) < 1024 := by
  unfold raw
  obtain ⟨a,b⟩ := hj
  interval_cases j <;> norm_num <;> omega

theorem counted : earlier = {3586,3587,3588,3589,3590,3591} ∧ enter = {1537,5635} := by
  constructor
  · apply Finset.ext
    intro x
    rw [earlier,mem_filter]
    norm_num [parent8,raw,Fin.ext_iff,Fin.val_ofNat]
    omega
  · apply Finset.ext
    intro x
    rw [enter,mem_filter]
    norm_num [parent9,raw,Fin.ext_iff,Fin.val_ofNat]
    omega

theorem rates : enter ⊆ fresh ∧ enter.card * 3840 = (univ : Finset Labels).card ∧
    fresh.card = 7674 ∧ fresh.card < enter.card * 3840 := by
  have e : earlier.card = 6 := by rw [counted.1]; decide +kernel
  have n : enter.card = 2 := by rw [counted.2]; decide +kernel
  have h : fresh.card = 7674 := by
    rw [fresh,card_sdiff_of_subset (subset_univ earlier),card_univ,Fintype.card_fin,e]
  rw [n,h,card_univ,Fintype.card_fin]
  refine ⟨?_,by decide,by decide,by decide⟩
  intro x hx
  rw [fresh,mem_sdiff,counted.1]
  rw [counted.2] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp
#print axioms rates
end Short2755.Primary.Trio.Hazard
