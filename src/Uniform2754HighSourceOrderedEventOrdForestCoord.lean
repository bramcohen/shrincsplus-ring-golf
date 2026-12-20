import Uniform2754HighSourceOrderedEventOrdForestDef
import Uniform2754HighSourceOrderedEventOrdForestMass
import Uniform2754HighSourceOrderedEventPairCount
import Uniform2754HighSourceOrderedEventSpecialTab
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (path : ℕ → Site) (bit : ℕ → Bool)
  (hp : ∀ s, path (s+1) = step (path s) (bit s))

def off (t : ℕ) (x : Site) : Forest.Off := zc x - zc (path t)
def fullRoots (t : ℕ) : Finset Site :=
  if 1 ≤ t ∧ t ≤ 45 then {rt path bit (t-1)} else ∅

theorem off_inj (t : ℕ) : Function.Injective (off path t) :=
  fun _ _ h => zc_inj (sub_left_inj.mp h)

theorem off_surj (t : ℕ) : Function.Surjective (off path t) :=
  by
    intro d
    let u := d + zc (path t)
    refine ⟨⟨u.val, ZMod.val_lt u⟩, ?_⟩
    change (u.val : ZMod 2049) - zc (path t) = d
    rw [ZMod.natCast_zmod_val]
    exact add_sub_cancel_right _ _

include hp in
theorem off_step (t : ℕ) (x : Site) (b : Bool) :
    off path (t+1) (step x b) = Forest.kidsd bit (off path t x) t b.toNat := by
  unfold off Forest.kidsd
  rw [hp,step_zc,step_zc]
  ring

include hp in
theorem off_rt {t : ℕ} (h : 1 ≤ t) :
    off path t (rt path bit (t-1)) = Forest.eps bit t := by
  obtain _|t := t
  · omega
  rw [rt, Nat.add_sub_cancel, off_step path bit hp]
  simp only [Forest.eps,Nat.add_sub_cancel,Forest.kidsd,
    off,sub_self,mul_zero,zero_add]
  cases bit t <;> decide

include hp in
theorem mem_full {t : ℕ} (h : 1 ≤ t) (ht : t ≤ 45) (x : Site) :
    x ∈ fullRoots path bit t ↔ off path t x = Forest.eps bit t := by
  rw [fullRoots,if_pos ⟨h,ht⟩,mem_singleton,← off_rt path bit hp h]
  exact (off_inj path t).eq_iff.symm

include hp in
theorem partner_full {t : ℕ} (h : 1 ≤ t) (ht : t ≤ 45) (x : Site) :
    rootPartner (fullRoots path bit t) x ↔
      off path t x = Forest.eps bit t + 1025 ∨ off path t x = Forest.eps bit t + 1024 := by
  have hs (y : Site) : off path t (sh y) = off path t y + 1024 := by
    unfold off
    rw [sh_zc]
    ring
  rw [rootPartner,mem_full path bit hp h ht,hs]
  apply or_congr
  · have hh : -(1024 : Forest.Off) = 1025 := by decide
    rw [← hh, ← sub_eq_add_neg,eq_sub_iff_add_eq]
  · simp only [fullRoots,if_pos (And.intro h ht),mem_singleton,exists_eq_left]
    rw [← off_rt path bit hp h,← hs]
    exact ⟨fun he => congrArg _ he.symm,fun he => off_inj path t he.symm⟩

include hp in
theorem parent_coords (s : ℕ) (z : Site) :
    ∃ x y : Site, parents z = {x,y} ∧ x ≠ y ∧
      off path s x = Forest.par0 bit (s+1) (off path (s+1) z) ∧
      off path s y = Forest.par1 bit (s+1) (off path (s+1) z) := by
  obtain ⟨x,hx⟩ := off_surj path s (Forest.par0 bit (s+1) (off path (s+1) z))
  obtain ⟨y,hy⟩ := off_surj path s (Forest.par1 bit (s+1) (off path (s+1) z))
  have ht : (2 : Forest.Off) * 1025 = 1 := by decide
  have h0 : step x false = z := by
    apply off_inj path (s+1)
    rw [off_step path bit hp,hx]
    simp only [Forest.kidsd,Forest.par0,Nat.add_sub_cancel,Bool.toNat_false,Nat.cast_zero]
    rw [mul_left_comm,ht]
    ring
  have h1 : step y true = z := by
    apply off_inj path (s+1)
    rw [off_step path bit hp,hy]
    simp only [Forest.kidsd,Forest.par1,Nat.add_sub_cancel,Bool.toNat_true,Nat.cast_one]
    rw [mul_left_comm,ht]
    ring
  refine ⟨x,y,?_,fun he => step_ne_bool y (by rw [← he,h0,he,h1]),hx,hy⟩
  ext w
  simp only [parents,mem_union,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  exact or_congr ⟨fun h => step_inj false (h.trans h0.symm),fun h => h ▸ h0⟩
    ⟨fun h => step_inj true (h.trans h1.symm),fun h => h ▸ h1⟩

#print axioms parent_coords
#print axioms partner_full
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
