import Alias29Geometry
import Uniform2752InteriorFoldRootElim
import Uniform2752InteriorFoldRootDeduct

/-! Physical dates and excess edges. D and O are the two direct
alternatives. X records an outer marker. First markers belong to the
distinguished first slot. Extra arrivals and guard witnesses have no
owner root. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Slot := Fin 44

inductive Role where
  | direct (t : Slot)
  | outer (t : Slot)
  | marker (t : Slot) (age : Fin 8)
  | first (t : Slot) (age : Fin 9)
  | arrival (date : Slot)
  | guard
deriving DecidableEq

def Role.root : Role → Option Slot
  | .direct t | .outer t | .marker t _ | .first t _ => some t
  | .arrival _ | .guard => none

def Role.date : Role → ℕ
  | .direct t | .arrival t => t.val
  | .outer t => t.val + 1
  | .marker t i => t.val + 2 + i.val
  | .first t i => t.val + 1 + i.val
  | .guard => 44

theorem Role.window {r : Role} {t : Slot} (owner : r.root = some t) :
    t.val ≤ r.date ∧ r.date ≤ t.val + 9 := by
  cases r <;> simp [root] at owner <;> subst t <;> simp only [date] <;> omega

structure Site where
  role : Role
  point : Fin 2049
  limit : role.date ≤ 45

def Eligible (x y : Site) : Prop :=
  x.role.date < y.role.date ∧ y.role.date ≤ x.role.date + 10 ∧
  (∃ t, x.role.root = some t ∧ t.val + (if y.role = .guard then 9 else 10) ≤ y.role.date) ∧
  reaches x.point.val (y.role.date - x.role.date) y.point.val

def excess (x y : Site) : ℚ :=
  if Eligible x y then 2^(11 - (y.role.date - x.role.date)) - 1 else 0

theorem excess_nonneg (x y : Site) : 0 ≤ excess x y := by
  unfold excess
  split
  · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  · exact le_rfl

theorem donor_window {x y : Site} {t : Slot} (owner : x.role.root = some t)
    (nz : excess x y ≠ 0) :
    t.val ≤ 35 ∧ t.val + (if y.role = .guard then 9 else 10) ≤ y.role.date ∧
    y.role.date ≤ t.val + 19 := by
  have h : Eligible x y := Classical.byContradiction fun bad => nz (by unfold excess; rw [if_neg bad])
  obtain ⟨_,hi,⟨v,hv,lo⟩,_⟩ := h
  rw [owner,Option.some.injEq] at hv
  subst v
  have w := Role.window owner
  have := y.limit
  refine ⟨?_,lo,by omega⟩
  split at lo
  · rename_i eq
    rw [eq,Role.date] at lo
    omega
  · omega

theorem donor_order {x y : Site} {t u : Slot} (owner : x.role.root = some t)
    (dest : y.role.root = some u) (nz : excess x y ≠ 0) : t < u := by
  have ng : y.role ≠ .guard := by intro eq; simp [eq,Role.root] at dest
  have h := (donor_window owner nz).2.1
  rw [if_neg ng] at h
  exact RootDeduct.order_of_lags (Role.window dest).2 h

/-- The D/O part of the transport at a fixed root-to-site lag. -/
def directRate (guard : Bool) (n : ℕ) : ℚ :=
  if guard && n == 9 then 3 else if n = 10 then 1 else 0

def outerRate (guard : Bool) (n : ℕ) : ℚ :=
  if guard && n == 9 then 7 else if n = 10 then 3 else if n = 11 then 1 else 0

theorem direct_bound {x y : Site} {t : Slot} (hd : x.role = .direct t) :
    excess x y ≤ directRate (decide (y.role = .guard)) (y.role.date - t.val) := by
  have e : x.role.date = t.val := by rw [hd,Role.date]
  by_cases nz : excess x y = 0
  · rw [nz]; unfold directRate; split_ifs <;> norm_num
  have lo := (donor_window (x := x) (t := t) (by rw [hd, Role.root]) nz).2.1
  have h : Eligible x y := Classical.byContradiction fun bad => nz (by unfold excess; rw [if_neg bad])
  have hi := h.2.1
  rw [excess,if_pos h,e]
  have n : y.role.date - t.val = 9 ∨ y.role.date - t.val = 10 := by split at lo <;> omega
  rcases n with n|n
  · have g : y.role = .guard := by split at lo <;> first | assumption | omega
    rw [n,decide_eq_true g]
    norm_num [directRate]
  · rw [n]; norm_num [directRate]

theorem outer_bound {x y : Site} {t : Slot} (ho : x.role = .outer t) :
    excess x y ≤ outerRate (decide (y.role = .guard)) (y.role.date - t.val) := by
  have e : x.role.date = t.val + 1 := by rw [ho,Role.date]
  by_cases nz : excess x y = 0
  · rw [nz]; unfold outerRate; split_ifs <;> norm_num
  have lo := (donor_window (x := x) (t := t) (by rw [ho, Role.root]) nz).2.1
  have h : Eligible x y := Classical.byContradiction fun bad => nz (by unfold excess; rw [if_neg bad])
  have hi := h.2.1
  rw [excess,if_pos h,e,show y.role.date - (t.val+1) = y.role.date - t.val - 1 by omega]
  have n : y.role.date - t.val = 9 ∨ y.role.date - t.val = 10 ∨ y.role.date - t.val = 11 := by
    split at lo <;> omega
  rcases n with n|n|n
  · have g : y.role = .guard := by split at lo <;> first | assumption | omega
    rw [n,decide_eq_true g]
    norm_num [outerRate]
  · rw [n]; norm_num [outerRate]
  · rw [n]; norm_num [outerRate]

#print axioms donor_order
#print axioms direct_bound
#print axioms outer_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites
