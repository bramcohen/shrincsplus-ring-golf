import Uniform2753Bridge
import Alias29Refusal
namespace Uniform2753.Bridge
open Finset BigOperators Alt131 Alias29.Shortage Alias29.SearchCost
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def accept (l t : ℕ) (s : Finset ℕ) (v : Ans) :=
  allowed (newNX l) (newCT l) KH t s (v.toNat % 2^144)

theorem accept_mean {i t : ℕ} (hi : i < 4) (ht : t < newCT i) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < newNX i) :
    (𝔼 v, if accept i t s v then (1:ℝ) else 0) = ((KH*s.card : ℕ) : ℝ)/Tt := by
  let l := i
  have hN : 0 < newNX l := (gates i hi).1.trans_le (gates i hi).2.1
  have hK : KH*newCT l*newNX l ≤ 2^144 := by
    rw [mul_right_comm]
    exact (gates i hi).2.2.1.le
  let R := Fin (2^144)
  let vals : Finset R := univ.filter (fun x => allowed (newNX l) (newCT l) KH t s x.val)
  have hv : vals.card = KH * s.card := card_allowed hN ht hK s hs
  let e : Fin (2^112) × R ≃ Ans :=
    (finProdFinEquiv.trans (finCongr (show 2^112*2^144 = (2:ℕ)^256 by decide))).trans
      BitVec.equivFin.symm.toEquiv
  have c : (univ.filter (fun v : Ans => accept l t s v)).card = #(univ (α:=Fin (2^112)) ×ˢ vals) := by
    refine (card_equiv e fun x => ?_).symm
    have hn : (e x).toNat = x.2.val + 2^144*x.1.val := rfl
    rw [mem_product,mem_filter,mem_filter]
    simp only [mem_univ,accept,hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.isLt,true_and]
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,c,card_product,card_univ,
    Fintype.card_fin,hv,card_ans,Tt]
  push_cast
  ring

def anyRank (i : ℕ) : ℚ := ((KH * newNX i : ℕ) : ℚ) / 2^144
theorem ratios : ∀ i < 4, anyRank i ≤ 1 ∧ chance i ≤ anyRank i ∧
    0 ≤ reject i ∧ anyRank i - chance i ≤ anyRank i * reject i := by decide +kernel

structure Ranks (i : ℕ) where
  carry : ℕ
  ranks : Finset ℕ
  fits : carry < newCT i
  inside : ∀ n ∈ ranks, n < newNX i
  size : ranks.card = newNS i

variable {i : ℕ} (r : Ranks i)
def good := accept i r.carry r.ranks
def raw := accept i r.carry (range (newNX i))
theorem valid_mean (hi : i < 4) :
    (𝔼 v, bit (good r) v) = (chance i : ℝ) := by
  unfold bit good
  rw [accept_mean hi r.fits r.ranks r.inside,r.size]
  unfold chance Tt
  push_cast
  norm_num
theorem raw_mean (hi : i < 4) :
    (𝔼 v, bit (raw r) v) = (anyRank i : ℝ) := by
  unfold bit raw
  rw [accept_mean hi r.fits _ (fun _ h => mem_range.mp h),card_range]
  unfold anyRank Tt
  push_cast
  norm_num
theorem good_raw (v : Ans) (hv : good r v) : raw r v := by
  simp only [good,raw,accept,allowed,decide_eq_true_eq,mem_range] at *
  exact ⟨hv.1,hv.2.1,r.inside _ hv.2.2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem scan (hi : i < 4) (L : List ι) (hd : L.Nodup) (len : L.length = offers i) :
    (loss i : ℝ) + (𝔼 f, failT (good r) (raw r) L 14 f) ≤ (pL i : ℝ) := by
  obtain ⟨hy,hxy,hu,hb⟩ := ratios i hi
  have h := failT_le _ _ (good_raw r) (valid_mean r hi) (raw_mean r hi)
    (by exact_mod_cast hy) (by exact_mod_cast hxy) (u:=(reject i:ℝ))
    (by exact_mod_cast hu)
    (by have e := (Rat.cast_le (K:=ℝ)).mpr hb; push_cast at e; exact e) L hd 14
  rw [len] at h
  exact (add_le_add_right h _).trans (by rw [←add_assoc];exact stage hi)
#print axioms scan
end
end Uniform2753.Bridge
