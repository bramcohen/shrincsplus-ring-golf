import Uniform2754ChainLateProofReturnRate

/-! One rate usable both before a first activation and after a paid release. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def pointRate (width t D : ℕ) (virgin : Bool) :=
  max (virginRate width t D)
    (if virgin = false ∧ 9 ≤ t then (1:ℚ) / returnDen D else 0)

theorem distant_separated {c s : Site} {D : ℕ} (h : distant c s D) :
    separated c s D := by
  obtain ⟨b,h,g⟩ := h
  refine ⟨b,?_⟩
  unfold forward at h g
  rw [Fin.ext_iff]
  omega

variable {k : Fin 3} {r t a D : ℕ} {H : Ticket → Prop}

theorem pointVirgin (ht : t ≤ 46) (x : Ticket) (s : Site) (virgin : Bool)
    (far : distant ((Event.path k x).site t) s D) :
    probability (fun y => offOwner k (Event.owner k x) y ∧ (Event.path k y).site t = s) ≤
      probability (offOwner k (Event.owner k x)) * pointRate (Event.width k) t D virgin :=
  (virginBound k ht x s D (distant_separated far)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (probNN _))

theorem pointReleased (x : Path) (s : Site) (hr : 0 < r) (rt : r ≤ t)
    (ht : t ≤ 46) (stable : Exposed k r H) (pos : 0 < a) (offset : a ≤ 4)
    (dist : rangeCase D) (init : ∀ y, H y → offsetAt x (Event.path k y) r a)
    (far : distant (x.site t) s D) :
    probability (fun y => H y ∧ (Event.path k y).site t = s) ≤
      probability H * releaseFee a * pointRate (Event.width k) t D false := by
  unfold pointRate
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by
    exact mul_nonneg (probNN _) (Nat.cast_nonneg _)))
  by_cases hit : ∃ y, H y ∧ (Event.path k y).site t = s
  · obtain ⟨y,hy,eq⟩ := hit
    have reach := ageRequired rt pos (init y hy) (eq.symm ▸ far : distant (x.site t)
      ((Event.path k y).site t) D)
    have age := (agePrice dist pos offset reach).1.1
    rw [if_pos (show false = false ∧ 9 ≤ t by exact ⟨rfl,by omega⟩),
      mul_assoc,←mul_div_assoc,mul_one]
    exact returnRate x s rt ht stable pos offset dist init far
  · have h := not_exists.mp hit
    rw [show probability (fun y => H y ∧ (Event.path k y).site t = s) = 0 by
      simp only [probability,Masks.ind,if_neg (h _),avgConst]]
    split
    · exact mul_nonneg (mul_nonneg (probNN _) (Nat.cast_nonneg _)) (by positivity)
    · simp

#print axioms pointReleased
#print axioms pointVirgin
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
