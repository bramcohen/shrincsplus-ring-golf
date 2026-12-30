import Uniform2752LargeFirstForest
import Uniform2752InteriorBandLateRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor

def tipKey (w : Contacts.Path) (s : ℕ) (u : ℕ × ℕ) :=
  (s+2+u.1,markerSite w s u.1 u.2)

theorem tip_inj {w : Contacts.Path} {s : ℕ} (late : 36 ≤ s) {A : Tips} (ha : A ∈ complete w s) :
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

theorem complete_guard {w : Contacts.Path} {s : ℕ} (late : 36 ≤ s) {A : Tips}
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

theorem tip_rounded (w : Contacts.Path) (s : ℕ) (late : 36 ≤ s)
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

#print axioms Refresh.tip_inj
#print axioms Refresh.complete_guard
#print axioms Refresh.tip_rounded
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
