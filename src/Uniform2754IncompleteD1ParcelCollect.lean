import Uniform2754IncompleteD1ParcelBatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (Below)
set_option Elab.async false

theorem packGroupsLe {w k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (phase : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z)
    (ys : List (List Parcel)) (src : ∀ p ∈ ys.flatten, Below w B p.word)
    (ok : ys.all (groupOK k s B) = true) :
    (ys.flatten.map (Parcel.value phase w f)).sum ≤
      (2:ℚ)^s * ((ys.map (packGroup phase w k s)).map (PackedRow.value phase w f)).sum := by
  induction ys with
  | nil => simp
  | cons xs ys ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.flatten_cons] at src ⊢
    rw [List.map_append,List.sum_append,List.map_cons,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (packGroupLe hw hk phase f nn xs
      (fun p hp => src p (List.mem_append_left _ hp)) ok.1)
      (ih (fun p hp => src p (List.mem_append_right _ hp)) ok.2)

def collectRows (phase w k s : ℕ) (xs : List Parcel) :=
  (groupParcels xs).map (packGroup phase w k s)

theorem collectLe {w k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (phase : ℕ) (f : State → ℚ) (nn : ∀ z, 0 ≤ f z)
    (xs : List Parcel) (src : ∀ p ∈ xs, Below w B p.word)
    (ok : (groupParcels xs).all (groupOK k s B) = true) :
    (xs.map (Parcel.value phase w f)).sum ≤
      (2:ℚ)^s * ((collectRows phase w k s xs).map (PackedRow.value phase w f)).sum := by
  rw [←((groupPerm xs).map (Parcel.value phase w f)).sum_eq]
  exact packGroupsLe hw hk phase f nn _ (fun p hp => src p ((groupPerm xs).mem_iff.mp hp)) ok

#print axioms collectLe
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
