import HeavyLaneOrder2752
import HeavyWindow2752
import HeavyBasketPrice2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}

def group40 (j n a c : ℕ) :=
  let t := 1/(2:ℚ)^(40-(j+1))
  grouped ⟨1-t,t,0⟩ ⟨1,4/2048,16/2048⟩ ⟨1,1/2048,1/2048⟩ n a c

def group44 (j n a c : ℕ) :=
  grouped ⟨1,1/(2:ℚ)^(44-(j+1)),0⟩
    ⟨1+4/2048,4/2048,16/2048⟩ ⟨1+1/2048,1/2048,1/2048⟩ n a c

theorem outside_window (i : Fin n) (h : i ∈ univ \ youngSet v) :
    i ∉ v.C ∧ begins v i ≤ oldEnd j := by
  have out := (mem_sdiff.mp h).2
  have nc : i ∉ v.C := fun c => out (mem_union_left _ c)
  exact ⟨nc,le_of_not_gt (fun h => out ((young_iff i nc).mpr h))⟩

theorem group40_eq (v : Population k n j x) (f : ℕ → ℕ → ℚ) :
    applyLanes (lanes40 v) f univ.toList =
      applyLanes id f (group40 j n (exactSnapshot v).profile.recent v.C.card) := by
  rw [← young_card,group40]
  refine (lanes_group (lanes40 v) f ⟨1-1/(2:ℚ)^(40-(j+1)),1/(2:ℚ)^(40-(j+1)),0⟩ ⟨1,4/2048,16/2048⟩ ⟨1,1/2048,1/2048⟩ (youngSet v) v.C
    (fun _ h => mem_union_left _ h) ?_ ?_ ?_).trans ?_
  · intro i c
    simp [lanes40,c]
  · intro i h
    obtain ⟨hy,nc⟩ := mem_sdiff.mp h
    have r := not_le.mpr ((young_iff i nc).mp hy)
    simp [lanes40,nc,joinCap,extraCap,r]
  · intro i h
    obtain ⟨nc,old⟩ := outside_window i h
    simp [lanes40,nc,joinCap,extraCap,old]
  · rw [Fintype.card_fin]

theorem group44_eq (v : Population k n j x) (f : ℕ → ℕ → ℚ) :
    applyLanes (lanes44 v) f univ.toList =
      applyLanes id f (group44 j n (exactSnapshot v).profile.recent v.C.card) := by
  rw [← young_card,group44]
  refine (lanes_group (lanes44 v) f ⟨1,1/(2:ℚ)^(44-(j+1)),0⟩ ⟨1+4/2048,4/2048,16/2048⟩ ⟨1+1/2048,1/2048,1/2048⟩ (youngSet v) v.C
    (fun _ h => mem_union_left _ h) ?_ ?_ ?_).trans ?_
  · intro i c
    simp [lanes44,c]
  · intro i h
    obtain ⟨hy,nc⟩ := mem_sdiff.mp h
    have r := not_le.mpr ((young_iff i nc).mp hy)
    simp [lanes44,nc,joinCap,extraCap,r]
  · intro i h
    obtain ⟨nc,old⟩ := outside_window i h
    simp [lanes44,nc,joinCap,extraCap,old]
  · rw [Fintype.card_fin]

#print axioms outside_window
#print axioms group40_eq
#print axioms group44_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
