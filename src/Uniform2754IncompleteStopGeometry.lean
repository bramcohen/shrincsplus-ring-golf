import Uniform2754HighSourceCoarse
import Alias29ContactsDeepSplit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- A center, visit or potential send, without testing the rank. -/
def ordinary (a w : Path) (j : ℕ) :=
  a.site (j+1) = w.site (j+1) ∨ a.site (j+1) = Sibling w j ∨ Sibling a j = Sibling w j

def pin (a w : Path) (i t : ℕ) (z : ℤ) :=
  (releaseFrame w i t).atSite 0 (a.site t) z

private theorem step_delta (x : Site) (b c : Bool) :
    Geometry.same ((step x b).val : ℤ) ((step x c).val + (b.toNat : ℤ) - c.toNat) := by
  simp only [Geometry.same, step, Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
  omega

private theorem orient_pin {a w : Path} {i t : ℕ} {d : ℤ}
    (h : Geometry.same ((a.site t).val : ℤ) ((w.site t).val + d)) :
    pin a w i t (if w.dir i then d else -d) := by
  unfold Geometry.same at h
  unfold pin releaseFrame FrameOf.atSite Geometry.same orient
  cases w.dir i <;> simp [size] <;> omega

private theorem delta_unique {a w : Path} {i t : ℕ} {d : ℤ}
    (lo : -4 ≤ d) (hi : d ≤ 4)
    (h : Geometry.same ((a.site t).val : ℤ) ((w.site t).val + d))
    (hit : pin a w i t 1) : d = 2*(w.dir i).toNat-1 := by
  unfold Geometry.same at h
  unfold pin releaseFrame FrameOf.atSite Geometry.same orient at hit
  cases hw : w.dir i <;> simp [hw, size] at hit ⊢ <;> omega

private theorem ordinary_delta {a w : Path} {j : ℕ} (h : ordinary a w j) :
    ∃ d : ℤ, -2 ≤ d ∧ d ≤ 2 ∧ d ≠ 2*(w.dir j).toNat-1 ∧
      Geometry.same ((a.site (j+1)).val : ℤ) ((w.site (j+1)).val + d) := by
  have sw := step_delta (w.site j) (!(w.dir j)) (w.dir j)
  have sa := step_delta (a.site j) (a.dir j) (!(a.dir j))
  rw [← w.follows j] at sw
  rw [← a.follows j] at sa
  change Geometry.same ((Sibling w j).val : ℤ) _ at sw
  change Geometry.same _ ((Sibling a j).val + (↑(a.dir j).toNat : ℤ) - _) at sa
  rcases h with h|h|h
  · refine ⟨0,by decide,by decide,by cases w.dir j <;> decide,by simp [h,Geometry.same]⟩
  · refine ⟨1-2*(w.dir j).toNat,?_,?_,?_,?_⟩
    all_goals cases hw : w.dir j <;> simp [hw, h, Geometry.same] at sw ⊢ <;> omega
  rw [h] at sa
  refine ⟨2*(a.dir j).toNat-2*(w.dir j).toNat,?_,?_,?_,?_⟩
  all_goals cases ha : a.dir j <;> cases hw : w.dir j <;>
    simp [ha, hw, Geometry.same] at sa sw ⊢ <;> omega

theorem ordinary_near {a w : Path} {i j : ℕ} (h : ordinary a w j) :
    ∃ z : ℤ, -4 ≤ z ∧ z ≤ 4 ∧ pin a w i (j+1) z := by
  obtain ⟨d,l,u,_,e⟩ := ordinary_delta h
  exact ⟨_,by split <;> omega,by split <;> omega,orient_pin e⟩

theorem ordinary_not_one {a w : Path} {j : ℕ} (h : ordinary a w j) :
    ¬pin a w j (j+1) 1 := by
  obtain ⟨d,l,u,ne,e⟩ := ordinary_delta h
  exact fun hit => ne (delta_unique (by omega) (by omega) e hit)

private theorem repair_delta {a w : Path} {j : ℕ} {c : Bool}
    (h : Pair (a.site (j+1)) (step (Sibling w j) c)) :
    ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧
      Geometry.same ((a.site (j+2)).val : ℤ) ((w.site (j+2)).val + d) ∧
      (a.site (j+1) ≠ Sibling w j → d = 2*(w.dir (j+1)).toNat-1 → c = !(w.dir (j+1))) := by
  obtain ⟨v,hv⟩ : ∃ v, step (Sibling w j) c = step (a.site (j+1)) v := by
    rcases h with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have diff (ne : a.site (j+1) ≠ Sibling w j) : v ≠ c := by
    rintro rfl
    have eq := childInjective (eqChild _ _ _ _ hv)
    unfold Geometry.same at eq
    apply ne
    apply Fin.ext
    omega
  have sw := step_delta (w.site j) (!(w.dir j)) (w.dir j)
  rw [← w.follows j] at sw
  change Geometry.same ((Sibling w j).val : ℤ) _ at sw
  have ha := step_delta (a.site (j+1)) (a.dir (j+1)) v
  rw [← hv, ← a.follows (j+1)] at ha
  let d : ℤ := 2*(1-2*((w.dir j).toNat:ℤ))+c.toNat+(a.dir (j+1)).toNat-v.toNat-(w.dir (j+1)).toNat
  have hc := bitNat c
  have hu := bitNat (a.dir (j+1))
  have ht := bitNat (w.dir (j+1))
  have hz := bitNat v
  have hb := bitNat (w.dir j)
  unfold bit at hc hu ht hz hb
  refine ⟨d, by unfold d;omega, by unfold d;omega, ?_, ?_⟩
  · change Geometry.same ((a.site (j+1+1)).val : ℤ) ((w.site (j+1+1)).val + d)
    rw [w.follows (j+1)]
    simp only [Geometry.same, step, Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at ha ⊢
    unfold Geometry.same at sw
    unfold d
    cases hw : w.dir j <;> simp [hw] at sw ⊢ <;> omega
  intro off eq
  have ne := diff off
  unfold d at eq
  cases c <;> cases v <;> cases hw : w.dir (j+1) <;> cases ht' : w.dir j <;>
    simp [hw, ht'] at ne eq ⊢ <;> omega

theorem repair_near {a w : Path} {i j : ℕ} {c : Bool}
    (h : Pair (a.site (j+1)) (step (Sibling w j) c)) :
    ∃ z : ℤ, -4 ≤ z ∧ z ≤ 4 ∧ pin a w i (j+2) z := by
  obtain ⟨d,l,u,e,_⟩ := repair_delta h
  exact ⟨_,by split <;> omega,by split <;> omega,orient_pin e⟩

theorem repair_one {a w : Path} {j : ℕ} {c : Bool}
    (h : Pair (a.site (j+1)) (step (Sibling w j) c))
    (off : a.site (j+1) ≠ Sibling w j)
    (hit : pin a w (j+1) (j+2) 1) : c = !(w.dir (j+1)) := by
  obtain ⟨d,l,u,e,p⟩ := repair_delta h
  exact p off (delta_unique l u e hit)

#print axioms repair_one
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
