import Uniform2752RetainedPrefixTape
import Uniform2752RetainedLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor Contacts.Labels
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 950000
set_option maxRecDepth 10000

section
theorem off_count (u n w z : ℕ) :
    (firstFiber u n w z).card ≤ (Fresh.ownerPairs u w (2^n) z).card := by
  refine card_le_card_of_injOn (fun x => (x.1.val,encode n x.2)) ?_ ?_
  · intro x h
    obtain ⟨off,e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨off,mem_range.mpr x.1.isLt⟩,mem_range.mpr (small n x.2)⟩,e⟩
  intro x _ y _ h
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (faithful n (Prod.mk.inj h).2)

theorem lag_count (x d z : ℕ) :
    (Reentry.fiber x d z).card ≤ (Fresh.fiber (x*2^d) (2^d) z).card := by
  refine card_le_card_of_injOn (fun v => x*2^d + encode d v) ?_ ?_
  · intro v h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (small d v) _⟩,(mem_filter.mp h).2⟩
  intro v _ w _ h
  exact faithful d (Nat.add_left_cancel h)

theorem off_rate (u n w z : ℕ) :
    (1 / ((u-1 : ℕ) : ℚ)) * ((firstFiber u n w z).card / (2:ℚ)^n) ≤
      Local.fresh u w n z / 2048 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (off_count u n w z)) (by positivity))
    (by positivity)) ?_
  unfold Local.fresh
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_right_comm (2048 * _),
    mul_div_cancel_left₀ _ (by norm_num : (2048:ℚ) ≠ 0)]
  rw [div_mul_div_comm,one_mul]

theorem lag_rate (d : Leg) :
    d.mass ≤ Fresh.released (d.src*2^(d.start-d.finish)) (d.start-d.finish) d.dst / 2048 := by
  unfold Fresh.released
  rw [div_right_comm,mul_div_cancel_left₀ _ (by norm_num : (2048:ℚ) ≠ 0)]
  unfold Leg.mass
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lag_count _ _ _)) (by positivity)
  positivity

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)

structure Visit (E : Finset (Tape45 u)) (n b z y : ℕ) : Prop where
  times : n ≤ b
  stop : b ≤ 45
  atSite : ∀ x ∈ E, ((walk45 hw x).site n).val = z
  common : ∀ x ∈ E, ∀ v ∈ E, ∀ i, n ≤ i → i < b →
    (walk45 hw x).dir i = (walk45 hw v).dir i
  exit : ∀ x ∈ E, ((walk45 hw x).site b).val = y

variable {D E : Finset (Tape45 u)} {n b z y : ℕ} {M : ℚ} {l : L}

theorem on_fresh (sub : E ⊆ D) (v : Visit hw E n b z y)
    (old : tapeBound hw o B l .fresh D M) :
    tapeBound hw o B l (.released b y) E
      (M * (Local.fresh u o.val n z / 2048 / 2^(b-n))) := by
  obtain ⟨outside,rfl,off⟩ := old
  have first := tape_first (omitSite := o.val) Prod.fst
    (initial45 hw (le_refl 45) D (1 / ((u-1 : ℕ) : ℚ)) (by positivity))
    sub v.times v.stop (fun _ _ => rfl)
    (fun x hx eq => off x (sub hx) (Fin.ext eq)) v.atSite v.common
  refine And.intro v.exit ?_
  rw [unitMass,if_neg outside,one_mul]
  intro V hv h
  refine (first V hv h).trans ?_
  have eq : b = n + (b-n) := (Nat.add_sub_of_le v.times).symm
  have le := div_le_div_of_nonneg_right (off_rate u n o.val z)
    (show (0:ℚ) ≤ 2^(b-n) by positivity)
  rw [mul_div_assoc,← div_mul_eq_div_div,← pow_add,← eq] at le
  exact le

theorem on_release (d : Leg) (sub : E ⊆ D) (v : Visit hw E d.start b d.dst y)
    (old : tapeBound hw o B l (.released d.finish d.src) D M)
    (pos : 0 ≤ M) (live : d.live) :
    tapeBound hw o B l (.released b y) E
      (M * (Fresh.released (d.src*2^(d.start-d.finish)) (d.start-d.finish) d.dst /
         2048 / 2^(b-d.start))) := by
  have next := tape_leg d old.2 sub live v.times v.stop
    (fun x hx => old.1 x (sub hx)) v.atSite v.common
  refine And.intro v.exit ?_
  intro V hv h
  exact (next V hv h).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (lag_rate d) (by positivity)) pos)
end

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)
variable {D E : Finset (Tape45 u)} {n b z y : ℕ} {M : ℚ} {l : L}

theorem extend_run (sub : E ⊆ D) (v : Visit hw E n b z y)
    (old : tapeBound hw o B l (.released n z) D M) :
    tapeBound hw o B l (.released b y) E (M * (1 / 2^(b-n))) := by
  refine And.intro v.exit ?_
  have h := tape_advance old.2 sub v.times v.stop (fun _ => ()) {()}
    (fun _ _ => mem_singleton_self _)
    (fun x hx x' hx' _ => ⟨rfl,v.common x hx x' hx'⟩)
  rw [card_singleton,Nat.cast_one] at h
  exact h

def numerator (u w n z : ℕ) : Last → ℚ
  | .fresh => Local.fresh u w n z
  | .released s a => Fresh.released (a*2^(n-s)) (n-s) z

def earlier (n : ℕ) : Last → Prop
  | .fresh => True
  | .released s _ => s < n

theorem next_position {d : Last} (sub : E ⊆ D) (v : Visit hw E n b z y)
    (prev : earlier n d) (old : tapeBound hw o B l d D M) :
    tapeBound hw o B l (.released b y) E (M * (numerator u o.val n z d / 2048 / 2^(b-n))) := by
  cases d with
  | fresh => exact on_fresh hw o B sub v old
  | released s a =>
    have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
      ((tapeLaw hw o B).total l (.released s a) _ D old)
    exact on_release hw o B ⟨s,n,a,z⟩ sub v old pos prev

theorem raise_rate {d : Last} {r p : ℚ} (old : tapeBound hw o B l d D M)
    (next : tapeBound hw o B l (.released b y) E (M * r)) (le : r ≤ p) :
    tapeBound hw o B l (.released b y) E (M * p) := by
  have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
    ((tapeLaw hw o B).total l d _ D old)
  exact ⟨next.1,fun V hv same => (next.2 V hv same).trans (mul_le_mul_of_nonneg_left le pos)⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
