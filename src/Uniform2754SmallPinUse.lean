import Uniform2754SmallPinExclude
import Uniform2754SmallPinRight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
open Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option Elab.async false
variable {f : FrameOf} {p a : Contacts.Path} {t c h : ℕ} {z : ℤ}

def CanUse (p a : Contacts.Path) (t h : ℕ) :=
  ∃ b d, step (a.site (t+h)) b = step (p.site (t+h)) d

theorem exclude (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+z)) (low : 0 ≤ z) (lt : z < size c)
    (early : c ≤ 1) (small : h ≤ 8) :
    ¬CanUse p a t h := by
  rintro ⟨b,d,r⟩
  by_cases u : c ≤ h
  · exact noChannel start e low lt u small b d r
  have hc : c=1 := by omega
  have hh : h=0 := by omega
  subst c h
  have l : z<2 := lt
  exact prior start e low (by omega) b d r

theorem necessary (start : f.atSite 0 (p.site t) 1)
    (e : f.atSite c (a.site (t+c)) (1024+size c)) (early : c ≤ 1)
    (small : h ≤ 8) (hit : CanUse p a t h) :
    c ≤ h ∧ ∀ i, c < i → i ≤ h → a.site (t+i) = p.site (t+i) := by
  obtain ⟨b,d,r⟩ := hit
  constructor
  · by_contra fail
    have hc : c=1 := by omega
    have hh : h=0 := by omega
    subst c h
    exact prior start e (by decide) (by decide) b d r
  exact fullRun start e (by have := size_pos c;omega) le_rfl small b d r

variable {k : Fin 3} {n j : ℕ} {r : Ticket} {A : Bucket n} {v : Names n}
theorem threePins (pin : pins j k A r v) (small : h ≤ 8) :
    let active := fun i : Fin 3 => CanUse (Event.path k r) (Event.path k (A (v.2 i))) (j+1) h
    ¬active 0 ∧ ¬active 1 ∧ (active 2 →
      Triple.near v.1 ≤ h ∧ ∀ i, Triple.near v.1 < i → i ≤ h →
        (Event.path k (A (v.2 2))).site (j+1+i) = (Event.path k r).site (j+1+i)) := by
  have m := ((admission k j r A v).mp pin).2
  have x := (m (v.2 0)).1 rfl
  have y := (m (v.2 1)).2.1 rfl
  have z := (m (v.2 2)).2.2 rfl
  have first := initial k r j
  refine ⟨exclude (c:=far v.1) (z:=0) first x.2.2 (by decide) ?_ ?_ small,
    exclude (c:=1) (z:=1) first y.2.2 (by decide) (by decide) le_rfl small,
    necessary (c:=Triple.near v.1) first z.2.2 ?_ small⟩
  · have := size_pos (far v.1);omega
  · unfold far;split <;> omega
  · unfold Triple.near;split <;> omega
#print axioms threePins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.PinWindow
