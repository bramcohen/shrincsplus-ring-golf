import Uniform2752InteriorBandFreshBasic
import Uniform2752InteriorBandLabelStep
import Uniform2752InteriorHistoryTape
import Uniform2752InteriorBandReleaseExcess

open scoped Classical
set_option autoImplicit false

/-! InteriorHistory2752 §2. Count all owner intervals and remove one.
The lower bound by q applies only at a supported date. -/
namespace Uniform2752InteriorBandRates
noncomputable section

def nh (n y : ℕ) := (n + 2048 - y) / 2049

def freshHits (u x s y : ℕ) :=
  nh (u * 2^s) y - (nh ((x+1) * 2^s) y - nh (x * 2^s) y)

theorem freshHits_le (u x s y : ℕ) (hy : y < 2049) :
    freshHits u x s y ≤ (u * 2^s + 2048) / 2049 - 2^s / 2049 := by
  unfold freshHits nh
  rw [Nat.add_mul, one_mul]
  omega

def FreshBound (u q s : ℕ) : Prop :=
  (q : ℚ) ≤ value (basic u q s) ∧
  ∀ x < u, ∀ y < 2049,
    2048 * (freshHits u x s y : ℚ) / (((u-1 : ℕ) : ℚ) * 2^s) ≤
      value (basic u q s) / q

theorem unsupported_zero {u q s : ℕ} (h : u * 2^s ≤ 1024) :
    value (basic u q s) = 0 := by
  simp [value,basic,h]

theorem fresh_bound {u q s : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (live : 1024 < u * 2^s) :
    FreshBound u q s := by
  unfold FreshBound
  rw [Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh.basic_max hu live]
  refine ⟨le_max_left _ _,fun x _ y hy => ?_⟩
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_comm _ (q:ℚ),← mul_assoc]
  refine le_trans ?_ (le_max_right _ _)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (freshHits_le u x s y hy)) (by positivity))
    (by positivity)

#print axioms freshHits_le
#print axioms unsupported_zero
#print axioms fresh_bound
end
end Uniform2752InteriorBandRates

/-! Identify the prefix-count formula with the actual fresh owner
pairs. Quotients label residue hits and remainders label suffixes. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh
open Finset Uniform2752InteriorBandRates
noncomputable section
set_option maxHeartbeats 800000

theorem residue_count (a n z : ℕ) (hz : z < 2049) :
    (fiber a n z).card = nh (a+n) z - nh a z := by
  rw [← Nat.card_Ico]
  unfold nh
  apply card_bij (fun i _ => i/2049)
  · intro i hi
    obtain ⟨r,e⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp r
    exact mem_Ico.mpr (by omega)
  · intro i hi j hj eq
    have x := (mem_filter.mp hi).2
    have y := (mem_filter.mp hj).2
    omega
  · intro t ht
    obtain ⟨lo,up⟩ := mem_Ico.mp ht
    exact ⟨2049*t+z,mem_filter.mpr ⟨mem_Ico.mpr (by omega),by omega⟩,by omega⟩

theorem owner_exact {u w z : ℕ} (hw : w < u) (hz : z < 2049) (s : ℕ) :
    (ownerPairs u w (2^s) z).card = freshHits u w s z := by
  let n := 2^s
  have pos : 0 < n := by unfold n; positivity
  have endpt := Nat.mul_le_mul_right n hw
  rw [Nat.succ_mul] at endpt
  have sub : fiber (w*n) n z ⊆ fiber 0 (u*n) z := by
    intro x hx
    obtain ⟨r,e⟩ := mem_filter.mp hx
    have := (mem_Ico.mp r).2
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),e⟩
  let F := fiber 0 (u*n) z \ fiber (w*n) n z
  have eq : F.card = freshHits u w s z := by
    unfold F freshHits
    rw [card_sdiff_of_subset sub,residue_count _ _ _ hz,residue_count _ _ _ hz,
      Nat.zero_add,Nat.add_mul,one_mul]
    have zero : nh 0 z = 0 := by unfold nh; omega
    rw [zero,Nat.sub_zero]
  rw [← eq]
  apply card_bij (fun p _ => p.1*n+p.2)
  · rintro ⟨i,j⟩ h
    obtain ⟨pair,e⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp pair
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have lt : j < n := mem_range.mp hj
    have top : i*n+j < u*n := block_lt (mem_range.mp hi) lt
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),e⟩,?_⟩
    intro bad
    obtain ⟨lo,up⟩ := mem_Ico.mp (mem_filter.mp bad).1
    rcases lt_or_gt_of_ne ne with h|h
    · exact (block_lt h lt).not_ge lo
    have bound := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at bound
    exact up.not_ge (bound.trans (Nat.le_add_right _ _))
  · rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
    have a : j < n := mem_range.mp (mem_product.mp (mem_filter.mp h).1).2
    have b : l < n := mem_range.mp (mem_product.mp (mem_filter.mp h').1).2
    dsimp at e
    rcases lt_trichotomy i k with lt|rfl|gt
    · have := block_lt lt a
      omega
    · exact Prod.ext rfl (Nat.add_left_cancel e)
    · have := block_lt gt b
      omega
  · intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨r,e⟩ := mem_filter.mp mem
    have top : x < u*n := by simpa using (mem_Ico.mp r).2
    have rem := Nat.mod_lt x pos
    have ident : x/n*n+x%n = x := by rw [mul_comm (x/n),Nat.div_add_mod]
    have ne : x/n ≠ w := by
      intro same
      rw [same] at ident
      exact out (mem_filter.mpr ⟨mem_Ico.mpr (by omega),e⟩)
    exact ⟨(x/n,x%n),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨ne,mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr top)⟩,
        mem_range.mpr rem⟩,by change (x/n*n+x%n)%2049 = z; rwa [ident]⟩,ident⟩

theorem rate_exact {u w z : ℕ} (hw : w < u) (hz : z < 2049) (s : ℕ) :
    rate u w s z = 2048 * (freshHits u w s z : ℚ) / (((u-1 : ℕ) : ℚ)*2^s) := by
  rw [rate,owner_exact hw hz s]
  simp

#print axioms residue_count
#print axioms owner_exact
#print axioms rate_exact
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Fresh

/-! Translate the uniform averages into the two units used by the
matching proof. A fresh start excludes only the target owner. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
open Finset Contacts Paths Batch Labels BandSites
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 800000

theorem released_cost (x n y : ℕ) :
    2048 * avg (fun w => if endpoint x n w = y then (1 : ℚ) else 0) ≤
      Fresh.released (2^n*x) n y := by
  have bound : (fiber x n y).card ≤ (Fresh.fiber (2^n*x) (2^n) y).card := by
    refine card_le_card_of_injOn (fun b => 2^n*x + encode n b) ?_ ?_
    · intro b hb
      have eq := (mem_filter.mp hb).2
      rw [endpoint,mul_comm x] at eq
      exact mem_filter.mpr ⟨mem_Ico.mpr
        ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (small n b) _⟩,eq⟩
    · intro b _ c _ eq
      exact faithful n (Nat.add_left_cancel eq)
  rw [avg_endpoint,← mul_div_assoc,Fresh.released]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)) (by positivity)

theorem edge_cost {x y : Site} (before : x.role.date < y.role.date)
    (fit : y.role.date ≤ x.role.date + 10 →
      reaches x.point.val (y.role.date-x.role.date) y.point.val →
      ∃ t, x.role.root = some t ∧ t.val + (if y.role = .guard then 9 else 10) ≤ y.role.date) :
    avg (fun w => if endpoint x.point.val (y.role.date-x.role.date) w = y.point.val
      then (1 : ℚ) else 0) ≤ excess x y / 2048 + 1 / 2048 := by
  rw [← add_div,add_comm,le_div_iff₀ (by norm_num),mul_comm]
  exact (released_cost _ _ _).trans (Fresh.edge_cap before fit)

variable {u : ℕ}

def offOwners (w : Fin u) := univ.erase w

theorem off_card (w : Fin u) : Fintype.card ↥(offOwners w) = u-1 := by
  rw [Fintype.card_coe,offOwners,card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin]

#print axioms off_card

theorem owner_cost (w : Fin u) (n y : ℕ) :
    2048 * avg (fun p : ↥(offOwners w) × Bits n =>
      if endpoint p.1.val.val n p.2 = y then (1 : ℚ) else 0) ≤ Fresh.rate u w.val n y := by
  let good := univ.filter (fun p : ↥(offOwners w) × Bits n => endpoint p.1.val.val n p.2 = y)
  have bound : good.card ≤ (Fresh.ownerPairs u w.val (2^n) y).card := by
    refine card_le_card_of_injOn (fun p => (p.1.val.val,encode n p.2)) ?_ ?_
    · intro p hp
      have ne := (mem_erase.mp p.1.property).1
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_erase.mpr ⟨fun h => ne (Fin.ext h),mem_range.mpr p.1.val.isLt⟩,
          mem_range.mpr (small n p.2)⟩,(mem_filter.mp hp).2⟩
    · intro p _ r _ eq
      exact Prod.ext (Subtype.ext (Fin.ext (congrArg Prod.fst eq)))
        (faithful n (congrArg Prod.snd eq))
  rw [avg,Fintype.card_prod,off_card,bitCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← mul_div_assoc,Fresh.rate]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)) (by positivity)

theorem center_mass (w : Fin u) :
    (u : ℚ) * avg (fun x => if x = w then (1 : ℚ) else 0) = 1 := by
  have pos : 0 < u := (Nat.zero_le _).trans_lt w.isLt
  simp only [avg,Fintype.card_fin,sum_ite_eq',mem_univ,if_true]
  field_simp

theorem off_mass (hu : 1 < u) (w : Fin u) (F : Fin u → ℚ) :
    (u : ℚ) * avg (fun x => if x ≠ w then F x else 0) =
      ((u-1 : ℕ) : ℚ) * avg (fun x : ↥(offOwners w) => F x.val) := by
  have eq : univ.filter (fun x => x ≠ w) = offOwners w := by
    ext x
    simp [offOwners]
  have pos : 0 < u := by omega
  have pos' : 0 < u-1 := by omega
  rw [avg,avg,Fintype.card_fin,off_card,← sum_filter,eq]
  have same : ∑ x : ↥(offOwners w), F x.val = ∑ x ∈ offOwners w, F x :=
    sum_attach (offOwners w) F
  rw [same]
  field_simp

theorem fresh_mass (hu : 1 < u) (w : Fin u) (n y : ℕ) :
    2048 * ((u : ℚ) * avg (fun x : Fin u => if x ≠ w then
      avg (fun b => if endpoint x.val n b = y then (1 : ℚ) else 0) else 0)) ≤
      ((u-1 : ℕ) : ℚ) * Fresh.rate u w.val n y := by
  rw [off_mass hu w (fun x => avg (fun b => if endpoint x.val n b = y then (1 : ℚ) else 0)),
    mul_left_comm]
  have h := owner_cost w n y
  rw [avg_prod] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The same initial center set is used for all later intervals. -/
theorem center_set_mass {q : ℕ} (hu : 1 < u) (w : Fin u) (S : Finset (Fin q))
    (F : Fin q → Fin u → ℚ) :
    (u : ℚ)^q * (∏ l, avg (fun x => if l ∈ S then (if x = w then (1 : ℚ) else 0)
      else if x ≠ w then F l x else 0)) =
    ((u-1 : ℕ) : ℚ)^(q-S.card) * ∏ l ∈ Sᶜ, avg (fun x : ↥(offOwners w) => F l x.val) := by
  have full : (u : ℚ)^q = ∏ _ : Fin q, (u : ℚ) := by simp
  have rest : ((u-1 : ℕ) : ℚ)^(q-S.card) = ∏ _ ∈ Sᶜ, ((u-1 : ℕ) : ℚ) := by
    rw [prod_const,card_compl,Fintype.card_fin]
  rw [full,← prod_mul_distrib,← prod_mul_prod_compl S,prod_eq_one,one_mul,
    rest,← prod_mul_distrib]
  · refine prod_congr rfl fun l hl => ?_
    simp only [if_neg (mem_compl.mp hl)]
    exact off_mass hu w (F l)
  · intro l hl
    simp only [if_pos hl]
    exact center_mass w

#print axioms center_set_mass
#print axioms center_mass
#print axioms off_mass
#print axioms fresh_mass
#print axioms released_cost
#print axioms edge_cost
#print axioms owner_cost
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Law
