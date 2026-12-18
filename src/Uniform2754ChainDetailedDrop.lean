import Uniform2754ChainDetailedSuccessor
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {d : ℚ} {T : ℕ → ℚ}

-- Retain the exact drop by L.card. This is required for low scalar spill.
def afterFee (d : ℚ) (s : H → Kind) (l : ℕ) :=
  (d^2)^(population s .one + population s .two) * d^(population s .fresh-l)

theorem dropShift {d : ℚ} (hd : 1 ≤ d) {T : ℕ → ℚ} (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    {A W L : Finset H} {k : Keys u b s} (hk : k ∈ Group.sector u b s A W L)
    (nz : (∏ j, base (s j) (Group.route k j)) ≠ 0) :
    potential d T (fun j => stepKind (s j) (Group.route k j)) ≤
    survivalCost d T (population s .center) (A.card + W.card + L.card) (follows (Group.route k)) * afterFee d s L.card := by
  let r := Group.route k
  have off : ∀ j, (s j = .one ∨ s j = .two) → (r j).shape = .dark := by
    intro j h
    by_contra n
    apply nz
    refine prod_eq_zero (mem_univ j) ?_
    change base (s j) (r j) = 0
    rcases h with e|e <;> simp [base,localCost,n,normalizedRate,e]
  have live : ∀ j, s j = .center → (r j).shape ≠ .dark := by
    intro j e
    have a : r j ∈ choices u b (s j) := List.get_mem .. 
    rw [e,choices,if_pos rfl] at a
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp a
    obtain ⟨y,_,eq'⟩ := List.mem_map.mp hx
    rw [←eq,←eq'];simp [Paired.Choice.shape]
  obtain ⟨a,w,l⟩ := (mem_filter.mp hk).2
  have q := massBalance s (Group.route k) off live
  rw [a,w,l] at q
  let v := fun j => stepKind (s j) (Group.route k j)
  obtain ⟨kc,tw,on,fr,ol,_⟩ := equations s (Group.route k) v (fun _ => rfl) off live
  have e : entered s (Group.route k) .fresh = L.card := by rw [←l,Group.active,Group.pool,filter_filter];rfl
  rw [e] at ol
  change potential d T v ≤ _
  unfold potential survivalCost afterFee follows
  rw [kc,tw,on,fr,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (nt _ (card_le_univ _))
  rw [show population v .older = population s .fresh - L.card by omega]
  apply Uniform2754.Small.shift (h:=population s .fresh-L.card) (l:=0) (t:=A.card+W.card+L.card) hd
  unfold follows at q
  omega

theorem dropPrice (hd : 1 ≤ d) (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    {G : Table H} (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    (u b : ℕ) (s : H → Kind) (i : ℕ) (t : H → Fin 4)
    (A W L : Finset H) (keepRank : Bool) :
    Group.subtotal u b s t G i A W L ≤
    uplift A.card W.card L.card * scalarBill u b s A W L d T keepRank * afterFee d s L.card := by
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
  have e := dropShift hd nt hk zero
  have y := Uniform2754.Small.scalar_nonneg hd nt (fun j => stepKind (s j) (r j)) 0
  have pr : 0 ≤ (if keepRank then rankPrice b r else 1) := by
    unfold rankPrice;split <;> positivity
  have nc := (show 0 ≤ potential d T (fun j => stepKind (s j) (r j)) from y).trans e
  have bound := scalarWeight b i s r G keepRank nc (fun j _ => (cap _ j).trans e)
  refine (mul_le_mul_of_nonneg_left bound (prod_nonneg fun _ _ => localPos ..)).trans ?_
  refine (mul_le_mul_of_nonneg_right p (mul_nonneg pr nc)).trans_eq ?_
  dsimp only [r]
  ring
#print axioms dropPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
