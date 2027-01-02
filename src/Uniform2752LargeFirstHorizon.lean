import Uniform2752LargeFirstAllocation
import Uniform2752LargeSweepColumns

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Donor
open Uniform2752InteriorBandTariff

def datedSite (w : Path) (v : ℕ × ℕ) : Prop :=
  v.1 ≤ 45 ∧ (v.1 = 45 → ∃ s i x, 36 ≤ s ∧ s+1+i = 44 ∧
    retainedTip (w.dir s) i x ∧ v.2 = markerSite w s i x)

theorem pick_date {w : Path} {s j : ℕ} {T : Terms} {m : Pick}
    (live : s < 44) (hm : m ∈ menu w j s T) {v : ℕ × ℕ} (hv : v ∈ pickSites w s m) :
    datedSite w v := by
  rw [menu] at hm
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact ⟨by dsimp; omega,fun bad => by dsimp at bad; omega⟩
  rcases mem_insert.mp hm with rfl|hm
  · rw [pickSites,mem_singleton] at hv
    subst v
    exact ⟨by dsimp; omega,fun bad => by dsimp at bad; omega⟩
  split at hm
  · simp at hm
  split at hm
  · obtain ⟨A,_,rfl⟩ := mem_image.mp hm
    rw [pickSites] at hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    have age : s+2+k.1.val ≤ 44 := by omega
    exact ⟨by exact age.trans (by decide),fun bad => ((Nat.ne_of_lt (lt_of_le_of_lt age (by decide : 44 < 45))) bad).elim⟩
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hm
  rw [pickSites] at hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨date,_,endpt⟩ := complete_inside ha hu
  refine ⟨date,fun eq => ⟨s,u.1,u.2,by omega,?_,endpt eq,rfl⟩⟩
  change s+2+u.1=45 at eq
  omega

theorem footprint_date {w : Path} {S : Finset ℕ} {j : ℕ} {T : ℕ → Terms}
    {m : S → Pick} (live : ∀ s ∈ S, s < 44) (mem : m ∈ plans w S j T)
    {v : ℕ × ℕ} (hv : v ∈ footprint w S m) : datedSite w v := by
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hv
  exact pick_date (live s.val s.property) (Fintype.mem_piFinset.mp mem s) h

end Refresh

namespace Refresh
open Contacts Donor
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions)

theorem guard_date {q : ℕ} {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} (ok : realizes p A f)
    (u : A) (date : datedSite w u.val)
    (guarded : p.pos (f u) 44 = w.site 44 ∨ p.pos (f u) 44 ∈ regions (w.site 44)) : u.val.1 ≤ 44 := by
  by_contra high
  have last : u.val.1 = 45 := by have := date.1; omega
  obtain ⟨s,i,x,late,eq,tip,target⟩ := date.2 last
  have loc : ∃ g, (g = 0 ∨ guardOffset g) ∧
      (p.pos (f u) 44).val ≡ (w.site 44).val + g [MOD 2049] := by
    rcases guarded with h|h
    · exact ⟨0,Or.inl rfl,by rw [h,add_zero]⟩
    obtain ⟨g,off,src⟩ := region_offset h
    exact ⟨g,Or.inr off,src⟩
  obtain ⟨g,off,src⟩ := loc
  apply protected_tip_miss w eq late tip off src
  refine ⟨fun _ => p.dir (f u) 44,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have h := ok u
  rw [last,target] at h
  change (p.pos (f u) (44+1)).val = _ at h
  rw [p.follows] at h
  simp only [endpoint,encode,pow_one,mul_zero,zero_add]
  rw [mul_comm]
  exact h

end Refresh

namespace Refresh
open Contacts Donor
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions)

theorem carry_labels {q : ℕ} {p : Tapes (Fin q)} {w : Path}
    {A : Finset (ℕ × ℕ)} {f : A → Fin q} (ok : realizes p A f)
    (dates : ∀ u ∈ A, datedSite w u)
    (guarded : Fin q → Bool)
    (off : ∀ l, guarded l = true → p.pos l 44 = w.site 44 ∨ p.pos l 44 ∈ regions (w.site 44))
    (t : Fin q → Path)
    (same : ∀ l i, i ≤ Columns.horizon (guarded l) → (t l).site i = p.pos l i) :
    ∀ u : A, ((t (f u)).site u.val.1).val = u.val.2 := by
  intro u
  have date := dates u.val u.property
  have bound : u.val.1 ≤ Columns.horizon (guarded (f u)) := by
    unfold Columns.horizon
    split
    · next h => exact guard_date ok u date (off _ h)
    exact date.1
  rw [same _ _ bound]
  exact ok u

end Refresh

#print axioms Refresh.footprint_date
#print axioms Refresh.guard_date
#print axioms Refresh.carry_labels
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
