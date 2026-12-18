import Alias29ContactsDebit
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

theorem opNonneg (F : Next) (nz : ∀ y j, 0 ≤ F y j)
    (b k r : ℕ) (y : Count) (h t n : ℕ) (flags : ℕ → Prop) :
    0 ≤ ordinaryPay b k r F y h t n flags := by
  rw [ordinaryPay]
  split
  · exact nz _ _
  split
  · exact mul_nonneg (by positivity) (nz _ _)
  rw [regular,Frame.gridPay]
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (div_nonneg (nz _ _) (by positivity))

theorem xpNonneg (F : Next) (nz : ∀ y j, 0 ≤ F y j)
    (b k : ℕ) (y : Count) (t n : ℕ) (flags : ℕ → Prop) :
    0 ≤ extraPay b k F y t n flags := by
  rw [extraPay]
  split
  · exact le_rfl
  rw [extra]
  refine sum_nonneg fun j _ => ?_
  unfold Frame.slotPay markUnit
  have z := nz y 0
  split_ifs <;> positivity

variable {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44)
  (b : Fin 11) (i : ℕ) (z : H → Fin (radix b.val))
  {m d x : ℚ} {g : H → Stage} (o : Overlay b.val g)
  {r : H → Run} (y : Count)
local notation "w" => fromRoute v
local notation "fr" => directionFrame p (fromRoute v) b.val z
local notation "next" => balance p v m d x (b.val+1)
local notation "t" => Finset.card (moving r)
local notation "n" => Frame.outcome b.val r z

variable (hm : 0 ≤ m) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (models : ∀ j, Models (p j) (fromRoute v) (4*b.val) (r j))
    (live : ∀ j, (p j).site (4*b.val) = (fromRoute v).site (4*b.val) ↔ (g j).live=true)
    (ends : liveAt p (fromRoute v) (4*(b.val+1)) ↔ y.k≠0)
include hm hd hx models live ends

theorem payFirst :
    primary p v b i z m d x ≤
    ordinaryPay b.val o.count.k i (fun _ => next) y (hit true r) t n (Frame.vacant r) := by
  have q := frameValue p v models z
  have e : (fr).r=radix b.val := rfl
  have l := debitLinear p v b i z hm hd hx
  have h := (fr).count
  rw [q,e] at h
  rw [Lanes.frac,q,e] at l
  rw [primary]
  split
  · exact opNonneg _ (fun _ a => balancePos p v hm hd hx _ a) ..
  rename_i ng
  rw [ordinaryPay]
  split
  · refine l.trans (mul_le_of_le_one_left (balancePos p v hm hd hx _ 0) ?_)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (by positivity)
  rename_i small
  split
  · exact l
  rename_i k
  by_cases z' : i=0 ∨ y.k=0
  · rw [regular_zero _ _ _ _ _ _ _ _ _ z' h]
    exact l
  have act := (liveCount p w o live).mpr k
  have off : ¬darkSpot p w b.val := fun gap => ng
    ⟨by rw [partEq p w models live];omega,act,ends.mpr (fun a => z' (Or.inr a)),gap⟩
  have q' := debitFine p v b i z hm hd hx (fun a => z' (Or.inl a)) act off
  have c : (fr).added=t-o.count.k-hit true r := by
    rw [directionFrame,fromEq]
    exact chargedRun p w models live
  refine q'.trans (le_of_eq ?_)
  simp only [Lanes.splitMass,q,e,c,regular,Frame.gridPay,laneUnit,laneIndex,if_neg z']
  rw [←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => by ring

theorem payExtra :
    vacantDebit p v b i z m d x ≤
    extraPay b.val o.count.k (fun _ => next) y t n (Frame.vacant r) := by
  rw [vacantDebit]
  split
  · rename_i u
    obtain ⟨h,act,last,gap⟩ := u
    rw [partEq p w models live] at h
    have k := (liveCount p w o live).mp act
    have a := ends.mp last
    obtain ⟨j,hj,empty⟩ := gap
    have f : Frame.vacant r j := by
      intro l
      exact physicalMark (models l) (mem_Icc.mp hj).1 (fun q => empty ⟨l,q⟩) _
    rw [extraPay,if_neg (by omega : ¬(t≥7 ∨ o.count.k=0)),extra]
    refine (debitLinear p v b i z hm hd hx).trans ?_
    have nz := balancePos p v hm hd hx (b.val+1) 0
    refine le_trans ?_ (single_le_sum (fun l _ => ?_) hj)
    · rw [Lanes.frac,frameValue p v models z,Frame.slotPay,if_pos f,markUnit,if_neg a]
      change (n:ℚ)/radix b.val * next 0 ≤ _
      exact le_of_eq (by ring)
    rw [Frame.slotPay,markUnit,if_neg a]
    split <;> positivity
  exact xpNonneg _ (fun _ j => balancePos p v hm hd hx _ j) ..

#print axioms payFirst
#print axioms payExtra
end
end Short2755.Primary.RootGame.Alias29.Reentry
