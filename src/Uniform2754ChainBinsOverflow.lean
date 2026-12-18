import Uniform2754ChainBinsWaive
import Uniform2754SmallPotential
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {r : H → Paired.Choice}

def follows (r : H → Paired.Choice) := produced r .center

def base (s : Kind) (r : Paired.Choice) := localCost false false 0 s r

def bump (sw sh : Bool) (s : Kind) (r : Paired.Choice) : ℚ :=
  if r.shape = .dark then 1 else
    if s = .older ∧ sw then 2 else if s = .fresh ∧ sh then 4 else 1

theorem single (sw sh : Bool) (t : Fin 4) (s : Kind) (r : Paired.Choice) :
    localCost sw sh t s r ≤ bump sw sh s r * base s r := by
  have e : (spike t r.shape.first:ℚ) ≤ 4 := by unfold spike;split_ifs <;> norm_num
  have z : (0:ℚ) ≤ (r.shape.atom 1).copies := Nat.cast_nonneg _
  have a := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℚ) _ : 0 ≤ ((r.shape.atom 1).copies:ℚ))
  by_cases h : r.shape = .dark
  · simp [bump,base,localCost,h]
  cases s <;> cases sw <;> cases sh <;> simp [bump,base,localCost,normalizedRate,h] <;>
    (try split) <;> linarith only [a,z]

omit [DecidableEq H] in
theorem bumps (sw sh : Bool) (s : H → Kind) (r : H → Paired.Choice) :
    (∏ j, bump sw sh (s j) (r j)) = (if sw then 2 else 1:ℚ)^(Group.active s .older r).card *
      (if sh then 4 else 1:ℚ)^(Group.active s .fresh r).card := by
  have eq (c : Kind) (d : ℚ) :
      d ^ (Group.active s c r).card =
        ∏ j, if s j = c ∧ (r j).shape ≠ .dark then d else 1 := by
    rw [Group.active,Group.pool,filter_filter,←prod_filter,prod_const]
  rw [eq,eq,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  cases s j <;> cases sw <;> cases sh <;> by_cases h : (r j).shape = .dark <;> simp [bump,h]

def uplift (a q l : ℕ) : ℚ := (if spikeW a q l then 2 else 1) * (if l = 1 then 4 else 1)

theorem localProduct (t : H → Fin 4) {A W L : Finset H} {k : Keys u b s}
    (hk : k ∈ Group.sector u b s A W L) :
    (∏ j, localCost (spikeW A.card W.card L.card) (spikeH L.card) (t j) (s j) (Group.route k j)) ≤
      uplift A.card W.card L.card * ∏ j, base (s j) (Group.route k j) := by
  obtain ⟨_,q,l⟩ := (mem_filter.mp hk).2
  have h := prod_le_prod (s:=univ) (fun j _ => localPos _ _ _ _ _)
    (fun j _ => single (spikeW A.card W.card L.card) (spikeH L.card) (t j) (s j) (Group.route k j))
  rw [prod_mul_distrib,bumps,q,l] at h
  refine h.trans_eq ?_
  unfold uplift spikeW spikeH
  by_cases hw : A.card=0 ∧ W.card=1 ∧ L.card=0
  · simp [hw.1,hw.2.1,hw.2.2]
  simp only [decide_eq_true_eq,if_neg hw,one_pow]
  by_cases hl : L.card=1 <;> simp [hl]

omit [DecidableEq H] in
theorem massBalance (s : H → Kind) (r : H → Paired.Choice)
    (off : ∀ j, (s j = .one ∨ s j = .two) → (r j).shape = .dark)
    (live : ∀ j, s j = .center → (r j).shape ≠ .dark) :
    follows r + produced r .two + produced r .one = population s .center +
      ((Group.active s .free r).card + (Group.active s .older r).card + (Group.active s .fresh r).card) := by
  unfold follows produced population Group.active Group.pool
  simp only [filter_filter,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have other : output (r j) = .center ∨ output (r j) = .two ∨ output (r j) = .one := by
    unfold output;split_ifs <;> simp
  by_cases h : (r j).shape = .dark
  · have n := mt (live j) (not_not.mpr h)
    simp [h,n]
  have n := not_or.mp (mt (off j) h)
  rcases other with e|e|e <;> cases z : s j <;> simp [z,h,e] at n ⊢

def potential (d : ℚ) (T : ℕ → ℚ) (s : H → Kind) :=
  T (population s .center) * Uniform2754.Small.factor d (population s .one)
    (population s .two) (population s .fresh) (population s .older)

def fee (d : ℚ) (s : H → Kind) :=
  (d^2)^(population s .one + population s .two) * d^(population s .fresh)

def survivalCost (d : ℚ) (T : ℕ → ℚ) (k m i : ℕ) := T i * (d^2)^(k+m-i)

theorem shift {d : ℚ} (hd : 1 ≤ d) {T : ℕ → ℚ} (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    {A W L : Finset H} {k : Keys u b s} (hk : k ∈ Group.sector u b s A W L)
    (nz : (∏ j, base (s j) (Group.route k j)) ≠ 0) :
    potential d T (fun j => stepKind (s j) (Group.route k j)) ≤
    survivalCost d T (population s .center) (A.card + W.card + L.card) (follows (Group.route k)) * fee d s := by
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
  unfold potential survivalCost fee follows
  rw [kc,tw,on,fr,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (nt _ (card_le_univ _))
  rw [show population v .older = population s .fresh - L.card by omega]
  rw [← Nat.add_assoc _ (A.card+W.card) L.card]
  apply Uniform2754.Small.shift hd
  unfold follows at q
  omega

#print axioms shift
#print axioms localProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
