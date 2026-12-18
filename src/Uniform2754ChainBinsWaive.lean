import Uniform2754ChainBinsBlend
import Uniform2754ChainHistoryGroupCompressed
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}

omit [DecidableEq H] in
theorem rowConst (b i : ℕ) (r : H → Run) (z : H → Fin (radix b)) (c : ℚ) :
    row b r z i (fun _ => c) = (Frame.outcome b r z:ℚ)/radix b * c := by
  have h : Frame.outcome b r z ≤ radix b := by
    unfold Frame.outcome admitted
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [row]
  split
  · rfl
  rw [←sum_mul,binTotal b _ h]

theorem waiveRow (b i : ℕ) (r : H → Run) (z : H → Fin (radix b))
    {V : ℕ → ℚ} {c : ℚ} (nz : 0 ≤ c) (cap : ∀ j ≤ 65, V j ≤ c) :
    row b r z i V ≤ c := by
  refine (rowMono _ _ _ _ _ (fun _ => c) cap).trans ?_
  rw [rowConst]
  have h : Frame.outcome b r z ≤ radix b := by
    unfold Frame.outcome admitted
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact mul_le_of_le_one_left nz (div_le_one_of_le₀ (Nat.cast_le.mpr h) (by positivity))

theorem waive (b i : ℕ) (s : H → Kind) (G : Table H) (r : H → Paired.Choice)
    {c : ℚ} (nz : 0 ≤ c) (cap : ∀ j ≤ 65, G (fun x => stepKind (s x) (r x)) j ≤ c) :
    Group.weight b i s G r ≤ c := by
  unfold Group.weight
  refine (div_le_div_of_nonneg_right (sum_le_sum fun z _ =>
    waiveRow b i (fun j => (r j).run) z nz cap) (by positivity)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have h : 0 < radix b := (limits b).1
  rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]

theorem localPos (sw sh : Bool) (t : Fin 4) (s : Kind) (r : Paired.Choice) :
    0 ≤ Group.localCost sw sh t s r := by
  cases s <;> simp only [Group.localCost,Group.normalizedRate] <;> split_ifs <;> positivity

def waived (u b : ℕ) (s : H → Kind) (t : H → Fin 4)
    (A W L : Finset H) (T : (H → Kind) → ℚ) :=
  ∑ k ∈ Group.sector u b s A W L,
    (∏ j, Group.localCost (Group.spikeW A.card W.card L.card) (Group.spikeH L.card) (t j) (s j)
      (Group.route k j)) * T (fun j => stepKind (s j) (Group.route k j))

theorem subtotalLe (u b : ℕ) (s : H → Kind) (t : H → Fin 4)
    (A W L : Finset H) (T : (H → Kind) → ℚ) (G : Table H) (i : ℕ)
    (nz : ∀ y, 0 ≤ T y) (cap : ∀ y j, j ≤ 65 → G y j ≤ T y) :
    Group.subtotal u b s t G i A W L ≤ waived u b s t A W L T := by
  exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
    (waive b i s G (Group.route k) (nz _) (cap _)) (prod_nonneg fun j _ => localPos ..))

def copies (rs : List Run) (live : Bool) :=
  (rs.map fun r => if (r.atSlot 3).live = live then (r.atom 1).copies else 0).sum

theorem initialCopies (live : Bool) : copies rootRuns live = if live then 1 else 15 := by
  cases live <;> decide +kernel

theorem arrivalCopies (x : ℕ) (h : x ≤ 4) (live : Bool) :
    copies (activeRuns x false ++ activeRuns x true) live =
      if live then 2*(16-2^x) else 48*(4-x)-2*(16-2^x) := by
  interval_cases x <;> cases live <;> decide +kernel

theorem survival (x : ℕ) (h : x ≤ 4) :
    let rs := activeRuns x false ++ activeRuns x true
    (copies rs true:ℚ)/(16*4096) = (16-(2:ℚ)^x)/32768 ∧
    (copies rs false:ℚ)/(16*4096) = 24*(4-(x:ℚ))/32768 - (16-(2:ℚ)^x)/32768 := by
  dsimp only
  rw [arrivalCopies x h,arrivalCopies x h]
  interval_cases x <;> norm_num

#print axioms subtotalLe
#print axioms survival
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
