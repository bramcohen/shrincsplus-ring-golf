import HeavyRates2752
import Uniform2754ChainLateProofGrid
import HeavyLaneOrder2752
import HeavyBasketPrice2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {v : Population k n j x}

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def youngSet (v : Population k n j x) := v.C ∪ window v (oldEnd j) (j+1)

theorem window_add (v : Population k n j x) {l m u : ℕ} (a : l ≤ m) (b : m ≤ u) :
    (window v l u).card = (window v l m).card + (window v m u).card := by
  have e : window v l u = window v l m ∪ window v m u := by
    ext i
    simp only [window,mem_union,mem_filter]
    by_cases r : i ∈ v.R <;> simp [r] <;> omega
  rw [e,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i h g
  exact (not_lt_of_ge (mem_filter.mp h).2.2) (mem_filter.mp g).2.1

theorem center_window (v : Population k n j x) (l u : ℕ) :
    (v.C ∪ window v l u).card = v.C.card + (window v l u).card := by
  apply card_union_of_disjoint
  exact v.separate.mono_right (fun _ h => mem_union_left _ (mem_filter.mp h).1)

theorem young_card (v : Population k n j x) :
    (youngSet v).card = (exactSnapshot v).profile.recent := by
  let z := j-j%4
  have hn : (youngSet v).card ≤ n := by simpa using card_le_univ (youngSet v)
  have e : (youngSet v).card =
      (v.C ∪ window v z (j+1)).card + (window v (z-4) z).card +
        (window v (z-8) (z-4)).card + (if j%4<2 then (window v (z-12) (z-8)).card else 0) := by
    rw [youngSet,center_window,center_window]
    have a := window_add v (l:=z-8) (m:=z-4) (u:=j+1) (by omega) (by unfold z; omega)
    have b := window_add v (l:=z-4) (m:=z) (u:=j+1) (by omega) (by unfold z; omega)
    have c := window_add v (l:=z-12) (m:=z-8) (u:=j+1) (by omega) (by unfold z; omega)
    change v.C.card + (window v (z - if j%4<2 then 12 else 8) (j+1)).card = _
    split_ifs <;> omega
  change _ = min n ((exactSnapshot v).w + (exactSnapshot v).X + (exactSnapshot v).Y +
    (if j%4 < 2 then (exactSnapshot v).Z else 0))
  exact (min_eq_right hn).symm.trans (congrArg (min n) e)

theorem young_iff (i : Fin n) (nc : i ∉ v.C) :
    i ∈ youngSet v ↔ oldEnd j < begins v i := by
  by_cases r : i ∈ v.R
  · simp [youngSet,window,nc,begins,r,(v.valid i r).2.1]
  · have u := (mem_union.mp ((mem_union.mp (v.all i)).resolve_right nc)).resolve_left r
    simp [youngSet,window,nc,begins,r,u]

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
