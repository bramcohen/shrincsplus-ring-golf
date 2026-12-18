import Uniform2754ChainBinsOverflow
import Uniform2754SmallReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paths Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {d : ℚ} {T : ℕ → ℚ}

def rankPrice (b : ℕ) (r : H → Paired.Choice) :=
  (∑ z : H → Fin (radix b), (Frame.outcome b (fun j => (r j).run) z:ℚ)/radix b) /
    (radix b:ℚ)^Fintype.card H

def scalarBill (u b : ℕ) (s : H → Kind) (A W L : Finset H)
    (d : ℚ) (T : ℕ → ℚ) (keepRank : Bool) :=
  ∑ k ∈ Group.sector u b s A W L, let r := Group.route k
    (∏ j, base (s j) (r j)) * (if keepRank then rankPrice b r else 1) *
    survivalCost d T (Paired.ChainHistory.population s .center) (A.card + W.card + L.card) (follows r)

theorem scalarWeight (b i : ℕ) (s : H → Kind) (r : H → Paired.Choice) (G : Table H)
    (keepRank : Bool) {c : ℚ} (nz : 0 ≤ c) (cap : ∀ j ≤ 65, G (fun x => stepKind (s x) (r x)) j ≤ c) :
    Group.weight b i s G r ≤ (if keepRank then rankPrice b r else 1) * c := by
  cases keepRank
  · simpa using waive b i s G r nz cap
  rw [Group.weight,if_pos rfl,rankPrice,div_mul_eq_mul_div,Finset.sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (by positivity)
  rw [←rowConst]
  exact rowMono _ _ _ _ _ _ cap

theorem priceBound (hd : 1 ≤ d) (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    {G : Table H} (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    (u b : ℕ) (s : H → Kind) (i : ℕ) (t : H → Fin 4)
    (A W L : Finset H) (keepRank : Bool) :
    Group.subtotal u b s t G i A W L ≤
    uplift A.card W.card L.card * scalarBill u b s A W L d T keepRank * fee d s := by
  unfold Group.subtotal scalarBill
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro k hk
  let r := Group.route k
  let M := (∏ j, base (s j) (r j))
  have pm : 0 ≤ M := prod_nonneg fun _ _ => localPos ..
  have pu : 0 ≤ uplift A.card W.card L.card := by unfold uplift;split_ifs <;> norm_num
  have p := localProduct t hk
  by_cases zero : M = 0
  · have q := le_antisymm (p.trans_eq (show uplift _ _ _ * M = 0 by rw [zero,mul_zero]))
      (prod_nonneg fun _ _ => localPos ..)
    dsimp only
    rw [q,zero_mul]
    change 0 ≤ _ * (M * _ * _) * _
    rw [zero];simp
  have e := shift hd nt hk zero
  have y := Uniform2754.Small.scalar_nonneg hd nt (fun j => stepKind (s j) (r j)) 0
  have pr : 0 ≤ (if keepRank then rankPrice b r else 1) := by
    unfold rankPrice;split <;> positivity
  have nc := (show 0 ≤ potential d T (fun j => stepKind (s j) (r j)) from y).trans e
  have bound := scalarWeight b i s r G keepRank nc (fun j _ => (cap _ j).trans e)
  refine (mul_le_mul_of_nonneg_left bound (prod_nonneg fun _ _ => localPos ..)).trans ?_
  refine (mul_le_mul_of_nonneg_right p (mul_nonneg pr nc)).trans_eq ?_
  dsimp only [r]
  ring
#print axioms priceBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
