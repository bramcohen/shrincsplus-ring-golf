import Uniform2754HighSourceOrderedEventOrdForestMoment

/-!
Tail moment version of OrdDateTransfer with variable run price. Only a doubled
position needs the extra root multiplier. Single roots have the ordinary
kid rate. A quiet successor gets a smaller forced price.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset
noncomputable section
local notation "C" => ZMod 2049

set_option maxHeartbeats 1000000

structure Table where
  u : ℚ
  lam : ℚ
  xi : ℚ
  credit : ℚ
  kap : ℚ
  cap : ℚ
  bg : ℚ
  q : ℚ
  rate : ℚ
  root : ℚ
  disc : ℚ
  near : C → ℚ
  boost : C → ℚ
  allow : C → Bool → Bool → Bool → Bool → Prop
  bad : Finset C
  vec : C → Bool → Bool → Dense.Vec
  bE : Bool → ℚ
  bO : Bool → ℚ
  cost : Bool → ℚ
  force : Bool → Bool → ℚ

namespace Table
variable (s : Table)

def weight (i : C) (k r n : Bool) : ℚ :=
  s.boost i * s.q * (if k then s.rate else 1) * (if r then (if k then s.root else s.rate) else 1) *
    (if !(k || r) && n then s.disc else 1)

def upper (i : C) (k r : Bool) : ℚ :=
  s.near i + (if k && r then 2 * s.cap else if k || r then s.cap else s.bg)

def Local (i : C) (k r n m : Bool) : Prop :=
  Input.stepOK s.u (s.upper i k r) (s.weight i k r n) (s.vec i (k || r) n) (s.vec (i+1) n m) ∧
  (i ∉ s.bad → s.bE (k || r) * (s.vec (i+1) n m).1 + s.upper i k r * (s.bO (k || r) * (s.vec (i+1) n m).2.2)
    ≤ s.cost (k || r) * s.weight i k r n ∧
  s.upper i k r * (s.bO (k || r) * (s.vec (i+1) n m).2.2) ≤ s.force (k || r) n * s.weight i k r n)

def End (i : C) (h n : Bool) : Prop :=
  0 ≤ (s.vec i h n).1 ∧ 0 ≤ (s.vec i h n).2.1 ∧ 0 ≤ (s.vec i h n).2.2 ∧
  (i ∉ s.bad → 0 ≤ s.bE h ∧ 0 ≤ s.bO h ∧
  Dense.bounded (1,0,1) (s.bE h) (s.vec i h n) ∧ Dense.bounded (s.u,1,1) (s.bO h) (s.vec i h n))

def Rates : Prop :=
  0 < s.q ∧ 1 ≤ s.rate ∧ s.rate ≤ s.root ∧ 0 < s.disc ∧ s.disc ≤ 1 ∧
  0 < s.kap ∧ 0 ≤ s.bg ∧ s.force false false ≤ s.force false true

end Table

structure Cert extends Table where
  u0 : 0 ≤ toTable.u
  u1 : toTable.u ≤ 1
  xi1 : 1 ≤ toTable.xi
  lam1 : 1 ≤ toTable.lam
  credit1 : 1 ≤ toTable.credit
  rates : toTable.Rates
  positive : ∀ i, 0 < toTable.boost i
  ends : ∀ i h n, toTable.End i h n
  checks : ∀ i k r n m, toTable.allow i k r n m → toTable.Local i k r n m

variable (s : Cert) (K R : Finset C)

theorem wt_pos (i : C) (k r n : Bool) : 0 < s.weight i k r n := by
  obtain ⟨hq,ht,hb,hd,_⟩ := s.rates
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have hb0 := lt_of_lt_of_le ht0 hb
  have := s.positive i
  unfold Table.weight
  split_ifs <;> positivity


def V (i : C) := s.vec i (decide (i ∈ K ∪ R)) (decide (i+1 ∈ K ∪ R))
def W (i : C) := s.weight i (decide (i ∈ K)) (decide (i ∈ R)) (decide (i+1 ∈ K ∪ R))
def P : ℚ := ∏ i, W s K R i
def A (i : C) := s.upper i (decide (i ∈ K)) (decide (i ∈ R))

def Fits : Prop := ∀ i : C, s.allow i (decide (i ∈ K)) (decide (i ∈ R))
  (decide (i+1 ∈ K ∪ R)) (decide (i+1+1 ∈ K ∪ R))

theorem step_le (fit : Fits s K R) (i : C) {a : ℚ} (ha : a ≤ A s K R i) :
    Input.stepOK s.u a (W s K R i) (V s K R i) (V s K R (i+1)) := by
  have hl := s.checks i (decide (i ∈ K)) (decide (i ∈ R))
    (decide (i+1 ∈ K ∪ R)) (decide (i+1+1 ∈ K ∪ R)) (fit i)
  have hx : (decide (i ∈ K) || decide (i ∈ R)) = decide (i ∈ K ∪ R) := by simp
  have hl := hl.1
  rw [hx] at hl
  change Input.stepOK s.u (A s K R i) (W s K R i) (V s K R i) (V s K R (i+1)) at hl
  have hv : 0 ≤ (V s K R (i+1)).2.1 ∧ 0 ≤ (V s K R (i+1)).2.2 := ⟨(s.ends _ _ _).2.1,(s.ends _ _ _).2.2.1⟩
  have h := mul_le_mul_of_nonneg_right ha hv.2
  exact ⟨le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha s.u0) hv.1)) hl.1,
    h.trans hl.2.1, (add_le_add le_rfl h).trans hl.2.2⟩

theorem line_bound (fit : Fits s K R) (a : C → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i)
    (c : C) (b : Dense.Vec) (d : ℚ) (hd : 0 ≤ d) (m i : ℕ)
    (h : Dense.bounded b d (V s K R (c + ↑(i+m)))) :
    Dense.bounded (Z3b s.u (fun j => a (c + ↑j)) b m i)
      (d * Pf (fun j => W s K R (c + ↑j)) m i) (V s K R (c + ↑i)) := by
  induction m generalizing i with
  | zero => simpa only [Z3b, Pf, mul_one, Nat.add_zero] using h
  | succ m ih =>
    have hi := ih (i+1) (by rw [show i+1+m = i+m.succ by omega]; exact h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hi
    have hs := step_le s K R fit (c + ↑i) (hb _)
    have hp : 0 ≤ d * Pf (fun j : ℕ => W s K R (c + ↑j)) m (i+1) := by
      rw [Pf_eq_prod]
      exact mul_nonneg hd (prod_nonneg fun _ _ => (wt_pos _ _ _ _ _).le)
    have ho := mul_le_mul_of_nonneg_left hi.2.2 (ha (c + ↑i))
    have he := mul_le_mul_of_nonneg_left hi.2.1
      (mul_nonneg s.u0 (ha (c + ↑i)))
    rw [Z3b, Pf]
    refine ⟨(add_le_add hi.1 he).trans ?_, ho.trans ?_, (add_le_add hi.1 ho).trans ?_⟩
    · convert mul_le_mul_of_nonneg_left hs.1 hp using 1 <;> ring
    · convert mul_le_mul_of_nonneg_left hs.2.1 hp using 1 <;> ring
    · convert mul_le_mul_of_nonneg_left hs.2.2 hp using 1 <;> ring

def lineP (c : C) := Pf (fun j => W s K R (c + ↑j)) 2048 0

theorem line_nonneg (c : C) : 0 ≤ lineP s K R c := by
  unfold lineP
  rw [Pf_eq_prod]
  exact prod_nonneg fun _ _ => (wt_pos _ _ _ _ _).le

theorem P_eq (c : C) : P s K R = lineP s K R c * W s K R (c-1) := by
  have e : c + (2048 : ℕ) = c-1 := by
    rw [sub_eq_add_neg, show ((2048 : ℕ) : C) = -1 by decide]
  unfold lineP P
  rw [Pf_eq_prod, ← e]
  simp only [zero_add]
  rw [← prod_range_succ (fun j : ℕ => W s K R (c + ↑j))]
  symm
  refine prod_bij (fun j _ => c + ↑j) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have h' := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at h'
  · intro j _
    exact ⟨(j-c).val, mem_range.mpr (ZMod.val_lt _), by rw [ZMod.natCast_zmod_val]; abel⟩

theorem cut_bound (fit : Fits s K R) {a : C → ℚ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i) (c : C) (good : c-1 ∉ s.bad) :
    cutB s.u a c ≤ s.cost (decide (c-1 ∈ K ∪ R)) * P s K R ∧
    a (c-1) * O2B s.u a c ≤ (s.force (decide (c-1 ∈ K ∪ R)) (decide (c ∈ K ∪ R))) * P s K R := by
  let h := decide (c-1 ∈ K ∪ R)
  have hh : (decide (c-1 ∈ K) || decide (c-1 ∈ R)) = h := by simp [h]
  have hp := s.checks (c-1) (decide (c-1 ∈ K)) (decide (c-1 ∈ R))
    (decide (c ∈ K ∪ R)) (decide (c+1 ∈ K ∪ R))
    (by simpa using fit (c-1))
  have hp := hp.2 good
  rw [sub_add_cancel] at hp
  rw [hh] at hp
  have hw : W s K R (c-1) = s.weight (c-1) (decide (c-1 ∈ K)) (decide (c-1 ∈ R))
      (decide (c ∈ K ∪ R)) := by simp [W]
  rw [← hw] at hp
  have he := (s.ends (c-1) h (decide (c-1+1 ∈ K ∪ R))).2.2.2 good
  have e : c + ↑(0+2048 : ℕ) = c-1 := by
    rw [sub_eq_add_neg, show ((0+2048 : ℕ) : C) = -1 by decide]
  have hE := (line_bound s K R fit a ha hb c (1,0,1) (s.bE h)
    he.1 2048 0 (by rw [e]; exact he.2.2.1)).1
  have hO := (line_bound s K R fit a ha hb c (s.u,1,1) (s.bO h)
    he.2.1 2048 0 (by rw [e]; exact he.2.2.2)).2.2
  rw [Z3b_std, Nat.cast_zero, add_zero] at hE
  rw [Nat.cast_zero, add_zero] at hO
  have hn := line_nonneg s K R c
  have ht : 0 ≤ (V s K R c).2.2 := (s.ends _ _ _).2.2.1
  have ho := mul_le_mul hO (hb (c-1)) (ha _) (mul_nonneg
    (mul_nonneg (he.2.1) hn) ht)
  rw [P_eq s K R c, cutB, O2B, mul_comm (a (c-1))]
  change _ ≤ s.bE h * lineP s K R c * _ at hE
  change _ ≤ s.bO h * lineP s K R c * _ * A s K R (c-1) at ho
  constructor
  · refine (add_le_add hE ho).trans ?_
    convert mul_le_mul_of_nonneg_right hp.1 hn using 1 <;> simp only [V, A, h, mul_add, mul_assoc, mul_comm, mul_left_comm]
  · refine ho.trans ?_
    convert mul_le_mul_of_nonneg_right hp.2 hn using 1 <;> simp only [V, A, h, mul_assoc, mul_comm, mul_left_comm]




theorem forced_bound (fit : Fits s K R) {a : C → ℚ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i)
    (cs : List C) (x : C) (hx : x ∉ K ∪ R) (good : x ∉ s.bad) :
    forcedB s.u a cs x ≤ s.force false (decide (x+1 ∈ K ∪ R)) * P s K R := by
  have hz : ∀ i, zeroAt a cs i ≤ A s K R i := by
    intro i
    unfold zeroAt
    split
    · exact (ha i).trans (hb i)
    · exact hb i
  simpa only [forcedB, add_sub_cancel_right, decide_eq_false hx] using
    (cut_bound s K R fit (zeroAt_nonneg ha cs) hz (x+1) (by simpa)).2

theorem product_le (b : ℚ) (ht : s.rate ≤ b) (hb : Disjoint K R ∨ s.root ≤ b) :
    P s K R ≤ (∏ i, s.boost i) * s.q^2049 * s.rate ^ K.card * b ^ R.card * s.disc ^ (Dense.starts (K ∪ R)).card := by
  have hu : (univ : Finset C).card = 2049 := by simp
  let f (i : C) := s.boost i * s.q * (if i ∈ K then s.rate else 1) *
      (if i ∈ R then b else 1) * (if i ∈ Dense.starts (K ∪ R) then s.disc else 1)
  obtain ⟨hq,hk,_,hd,_⟩ := s.rates
  have hk' := lt_of_lt_of_le zero_lt_one hk
  have he (i : C) : W s K R i ≤ f i := by
    have := s.positive i
    simp only [W,Table.weight,f,Dense.starts,mem_filter,mem_univ,true_and,mem_union,
      not_or,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not,
      decide_eq_true_eq]
    apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
    apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
    split_ifs with hr h
    · exact hb.resolve_left (fun hdis => Finset.disjoint_left.mp hdis h hr)
    · exact ht
    · exact le_rfl
  refine le_trans (Finset.prod_le_prod (s := univ) (fun i _ => (wt_pos s _ _ _ _).le) (fun i _ => he i)) ?_
  unfold f
  simp only [prod_mul_distrib,prod_const,hu]
  rw [prod_ite_mem univ K (fun _ => s.rate),prod_ite_mem univ R (fun _ => b),
    prod_ite_mem univ (Dense.starts (K ∪ R)) (fun _ => s.disc)]
  simp only [univ_inter,prod_const,le_refl]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
