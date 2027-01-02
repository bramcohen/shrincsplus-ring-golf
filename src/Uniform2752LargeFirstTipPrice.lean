import Uniform2752LargeFirstTree
import Uniform2752InteriorBandLateForest
import Uniform2752InteriorBandLateRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts.EndTree

def liftTip (u : ℕ × ℕ) : Mark := (u.1,u.2)

theorem liftTip_inj : Function.Injective liftTip := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  simpa [liftTip] using eq

theorem lift_branches {h i x : ℕ} {A : Tips} (ha : A ∈ branches h i x) :
    A.image liftTip ∈ tree i x h := by
  induction h generalizing i x A with
  | zero => simp [branches] at ha
  | succ h ih =>
    rw [branches] at ha
    obtain ⟨⟨L,R⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨l,r⟩ := mem_product.mp mem
    rw [tree]
    refine mem_image.mpr ⟨(L.image liftTip,R.image liftTip),mem_product.mpr ⟨?_,?_⟩,
      (image_union L R).symm⟩
    · rcases mem_insert.mp l with e|z
      · change L = _ at e
        rw [e,image_singleton]
        exact mem_insert_self _ _
      exact mem_insert_of_mem (by simpa using ih z)
    · rcases mem_insert.mp r with e|z
      · change R = _ at e
        rw [e,image_singleton]
        apply mem_insert.mpr
        left
        simp [liftTip]
      exact mem_insert_of_mem (by simpa using ih z)

theorem lift_complete (w : Path) (s : ℕ) {A : Tips} (ha : A ∈ complete w s) :
    A.image liftTip ∈ forest (44-s) (!w.dir s).toNat := by
  by_cases hs : s = 43
  · subst s
    rw [complete,if_pos rfl,mem_singleton] at ha
    subst A
    rw [forest,if_pos (by decide : 44-43=1),image_singleton]
    exact mem_singleton_self _
  rw [complete,if_neg hs] at ha
  rw [forest,if_neg (by omega : 44-s ≠ 1)]
  simpa using lift_branches ha

theorem complete_bill (w : Path) (s : ℕ) (p : ℚ) (pos : 0 < p) (small : p ≤ 1) :
    ∑ A ∈ complete w s, p^A.card ≤ fee (44-s) p := by
  let k : Tips → Term := fun A => A.image liftTip
  have inj : Function.Injective k := by
    intro A B eq
    ext x
    have h : liftTip x ∈ A.image liftTip ↔ liftTip x ∈ B.image liftTip := by rw [show A.image liftTip = B.image liftTip from eq]
    simpa only [mem_image, liftTip_inj.eq_iff,exists_eq_right] using h
  have sub : (complete w s).image k ⊆ forest (44-s) (!w.dir s).toNat := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact lift_complete w s hb
  refine le_trans ?_ (forest_bound p pos small (44-s) (!w.dir s).toNat)
  unfold Contacts.EndTree.bill
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun A _ _ => by positivity))
  rw [sum_image inj.injOn]
  exact sum_le_sum fun A _ => by rw [show (k A).card = A.card from card_image_of_injective A liftTip_inj]

end Refresh

namespace Refresh
open Contacts.EndTree

theorem complete_price {X : Type} [DecidableEq X] (w : Path) (s : ℕ)
    (k : ℕ × ℕ → X) (P : X → ℚ) (p : ℚ) (pos : 0 < p) (small : p ≤ 1)
    (inj : ∀ A ∈ complete w s, Set.InjOn k A)
    (cost : ∀ A ∈ complete w s, ∀ u ∈ A, P (k u) ≤ p)
    (nn : ∀ x, 0 ≤ P x) :
    ∑ A ∈ (complete w s).image (fun A => A.image k), ∏ x ∈ A, P x ≤ fee (44-s) p := by
  refine le_trans ?_ (complete_bill w s p pos small)
  refine le_trans (sum_image_le_of_nonneg (fun A _ => prod_nonneg fun x _ => nn x)) ?_
  apply sum_le_sum
  intro A ha
  rw [prod_image (inj A ha),← prod_const]
  exact prod_le_prod (fun _ _ => nn _) (cost A ha)

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor

def tipKey (w : Path) (s : ℕ) (u : ℕ × ℕ) :=
  (s+2+u.1,markerSite w s u.1 u.2)

theorem tip_inj {w : Path} {s : ℕ} (late : 36 ≤ s) {A : Tips} (ha : A ∈ complete w s) :
    Set.InjOn (tipKey w s) A := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
  have same : s+2+i = s+2+j := congrArg Prod.fst eq
  obtain rfl := Nat.add_left_cancel same
  have hit : markerSite w s i x = markerSite w s i y := congrArg Prod.snd eq
  have date : s+2+i ≤ 45 := (complete_inside ha hx).1
  have pow : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) (show i ≤ 7 by omega)
  have smallX : x ≤ 2^i := (complete_inside ha hx).2.1
  have smallY : y ≤ 2^i := (complete_inside ha hy).2.1
  have m : x ≡ y [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (outerChild w s * 2^i + 1024) hit
  unfold Nat.ModEq at m
  rw [Nat.mod_eq_of_lt (by omega : x < 2049),Nat.mod_eq_of_lt (by omega : y < 2049)] at m
  rw [m]

theorem complete_guard {w : Path} {s : ℕ} (late : 36 ≤ s) {A : Tips}
    (ha : A ∈ complete w s) {u : ℕ × ℕ} (hu : u ∈ A)
    {d : Leg} (finish : d.finish = 44)
    (source : ∃ g, guardOffset g ∧ d.src ≡ (w.site 44).val + g [MOD 2049])
    (target : (d.start,d.dst) = tipKey w s u) : d.delta = 0 := by
  obtain ⟨date,_,tip⟩ := complete_inside ha hu
  have start : d.start = s+2+u.1 := congrArg Prod.fst target
  apply guard_terminal_zero w d finish (by omega) source
  intro last
  exact ⟨s,u.1,u.2,late,by omega,tip (by omega),congrArg Prod.snd target⟩

end Refresh

namespace Refresh

theorem tip_rounded (w : Path) (s : ℕ) (late : 36 ≤ s)
    (C D r : ℕ) (pc : 0 < C) (pd : 0 < D) (pr : 0 < r) (le : r ≤ D)
    (P : ℕ × ℕ → ℚ) (nn : ∀ x, 0 ≤ P x)
    (cap : ∀ A ∈ complete w s, ∀ u ∈ A, P (tipKey w s u) ≤ r / (D:ℚ)) :
    ∑ A ∈ (complete w s).image (fun A => A.image (tipKey w s)), ∏ x ∈ A, P x ≤
      (Uniform2752InteriorBandRates.complete C D (44-s) r : ℚ) / C := by
  have small : r / (D:ℚ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast le
  exact (complete_price w s (tipKey w s) P (r / (D:ℚ)) (by positivity) small
    (fun _ ha => tip_inj late ha) cap nn).trans
      (Contacts.EndTree.fee_le C D (44-s) r pc pd pr)

end Refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
