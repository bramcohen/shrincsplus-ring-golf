import Alias29Shortage

/-! Concrete residue map and full-list probability for the seven Alias29 shapes.
The balance and point-mass arguments follow Match.SignerModel. -/
namespace Alias29.Shortage
open Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open ShrincsGolfCandidate.Match.Shp Alias29.SearchCost
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
abbrev Ans := BitVec 256
abbrev Node := BitVec 129
theorem card_ans : Fintype.card Ans = 2^256 := by
  exact (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
def HI_A : Nat := 131
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)
def rsd (b : Nat) (x : Node) : Fin (2 ^ b) := ⟨x.toNat % 2 ^ b, Nat.mod_lt _ (by positivity)⟩

theorem toNat_merkle (v : Ans) : (merkleNodeOf v).toNat = v.toNat % 2 ^ 120 + v.toNat / 2 ^ 128 % 2 ^ 64 % HI_A * 2 ^ 120 := by
  have h1 : (v.extractLsb' 0 120).toNat = v.toNat % 2 ^ 120 := by simp [BitVec.extractLsb'_toNat]
  have h2 : (v.extractLsb' 128 64).toNat = v.toNat / 2 ^ 128 % 2 ^ 64 := by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, h1, h2]
  refine Nat.mod_eq_of_lt ?_
  have := Nat.mod_lt v.toNat (show 0 < 2 ^ 120 by norm_num)
  have := Nat.mod_lt (v.toNat / 2 ^ 128 % 2 ^ 64) (show 0 < HI_A by decide)
  show _ + _ % HI_A * _ < _
  have hA : HI_A = 131 := rfl
  rw [hA] at *
  omega

open Finset in
theorem bal_rsd {b : Nat} (hb : b ≤ 120) : Bal fun v : Ans => rsd b (merkleNodeOf v) := by
  have hp : 2 ^ (256 - b) * 2 ^ b = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
  let e : Fin (2 ^ (256 - b)) × Fin (2 ^ b) ≃ Ans := (finProdFinEquiv.trans (finCongr hp)).trans BitVec.equivFin.symm.toEquiv
  have he : ∀ x, rsd b (merkleNodeOf (e x)) = x.2 := by
    intro x
    apply Fin.ext
    have hx : (e x).toNat = x.2.1 + 2 ^ b * x.1.1 := rfl
    show (merkleNodeOf (e x)).toNat % 2 ^ b = x.2.1
    rw [toNat_merkle, hx]
    obtain ⟨d, hd⟩ : 2 ^ b ∣ 2 ^ 120 := pow_dvd_pow 2 hb
    have : ∀ u w : Nat, (u % 2 ^ 120 + w * 2 ^ 120) % 2 ^ b = u % 2 ^ b := fun u w => by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb), Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hb).mul_left w), Nat.add_zero, Nat.mod_mod]
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.2]
  intro r
  have : #{v : Ans | rsd b (merkleNodeOf v) = r} = #{x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2 = r} := by
    refine (card_equiv e fun x => ?_).symm
    simp only [mem_filter, mem_univ, true_and, he]
  rw [this, show ({x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2 = r} : Finset _) = univ ×ˢ {r} by ext x; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton], card_product, card_univ, card_singleton,
    Fintype.card_fin, Fintype.card_fin, card_ans, mul_one, hp]

open Finset in
/-- No node value has more than a share `2 ^ -126` of the answers. -/
theorem share_merkle (y : Node) : (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ 1 / 2 ^ 126 * Fintype.card Ans := by
  have h1 : #{v : Ans | merkleNodeOf v = y} ≤ #(range (2 ^ 8) ×ˢ (range (2 ^ 57) ×ˢ range (2 ^ 64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat / 2 ^ 120 % 2 ^ 8, v.toNat / 2 ^ 128 % 2 ^ 64 / HI_A, v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, show HI_A = 131 from rfl]
      omega
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      have e1 := congrArg BitVec.toNat (hv.trans hw.symm)
      rw [toNat_merkle, toNat_merkle] at e1
      simp only [Prod.mk.injEq, show HI_A = 131 from rfl] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product, card_product, card_range, card_range, card_range] at h1
  rw [card_ans]
  calc (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ ((2 ^ 8 * (2 ^ 57 * 2 ^ 64) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by norm_num


def bits : Shp → Bool
  | .tip _ => true
  | .join b _ l r => decide (b ≤ 120) && bits l && bits r

theorem balanced : ∀ s, bits s = true → BalAt merkleNodeOf rsd s
  | .tip _,_ => trivial
  | .join _ _ _ _,h => by
    simp only [bits,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨bal_rsd h.1.1,balanced _ h.1.2,balanced _ h.2⟩

theorem bal (i : ℕ) (hi : i < 7) : BalAt merkleNodeOf rsd (tr i) :=
  balanced _ ((show ∀ j < 7, bits (tr j) = true by decide +kernel) i hi)

theorem wf (i : ℕ) (hi : i < 7) : (tr i).WF := wfb_sound _ (checked i hi).1

def quant (i : ℕ) : ℚ := if i=3 then 1/2^132 else shortage i
theorem full_bound (i : ℕ) (hi : i < 7) : errF (1/2^126) (tr i) ≤ (quant i : ℝ) := by
  interval_cases i
  · exact err0
  · exact err1
  · exact err2
  · simpa [quant] using err3
  · exact err4
  · exact err5
  · exact err6

theorem sparse_error : ∀ s, errG (1/2^126) s ≤ errF (1/2^126) s + (sq s : ℝ)*(1/2^126)
  | .tip _ => by simp [errG,errF,sq]
  | .join b n l r => by
    have hp : 0 ≤ pE b l.cap n := (pr_nonneg _).trans (le_max_left _ _)
    have extra : 0 ≤ ((4*l.cap:ℕ):ℝ)^2 * (1/2^126 * pE b l.cap n) +
        ((4*l.cap:ℕ):ℝ)^4 * (1/2^126)^2 := by positivity
    rw [errG,errF,sq]
    push_cast at *
    linarith only [extra,sparse_error l,sparse_error r]

theorem sparse_bound (i : ℕ) (hi : i < 7) :
    errG (1/2^126) (tr i) ≤ (quant i : ℝ) + 1/2^86 := by
  refine (sparse_error _).trans (add_le_add (full_bound i hi) ?_)
  have hm : (sq (tr i) : ℝ) ≤ 2^40 := by exact_mod_cast (checked i hi).2.1
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (by norm_num)

theorem scan_failure (A : Scan merkleNodeOf rsd) (i : ℕ) (hi : i < 7) :
    pr (fun o : Orc Node Ans (tr i) => ¬ Fulln A (tr i) o) ≤ (quant i : ℝ) :=
  (full_fail A _ share_merkle _ (wf i hi) (bal i hi)).trans (full_bound i hi)

theorem lazy_failure (i : ℕ) (hi : i < 7) :
    pr (fun o : Orc Node Ans (tr i) => ¬ Goodn merkleNodeOf rsd (tr i) o) ≤
      (quant i : ℝ) + 1/2^86 :=
  (good_fail merkleNodeOf rsd _ share_merkle _ (wf i hi) (bal i hi)).trans (sparse_bound i hi)

#print axioms scan_failure
#print axioms lazy_failure
end Alias29.Shortage
