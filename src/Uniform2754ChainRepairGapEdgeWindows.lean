import Uniform2754HighSourceOrbitFirstMiddle

/-! The short windows used in the coefficient calculation, and the common width-58
window available in each of the six longest gaps. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def shortDepth (j i : ℕ) :=
  min (34-j) (if i = 0 then 10 else if i = 1 then 9 else if i ≤ 3 then 8 else 7)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem shortBounds : ∀ j : Fin 26, ∀ i : Fin 6,
    let d := shortDepth j.val i.val
    j.val+12+d ≤ 46 ∧ d ≤ 10 ∧ 512 ≤ (i.val+1 : ℤ)*size d ∧
      (i.val+1 : ℤ)*size d ≤ 1024 := by
  decide +kernel

variable {j : ℕ} {i : Fin 63}

def short (hj : j < 26) (hi : i.val < 6) : WindowPlan j i where
  offset := 0
  width := i.val+1
  depth := shortDepth j i.val
  left := le_rfl
  inside := by omega
  right := by omega
  time := (shortBounds ⟨j,hj⟩ ⟨i.val,hi⟩).1
  space := (shortBounds ⟨j,hj⟩ ⟨i.val,hi⟩).2.2.2

theorem shortLimit (hj : j < 26) (hi : i.val < 6) : (short hj hi).depth ≤ 11 :=
  (shortBounds ⟨j,hj⟩ ⟨i.val,hi⟩).2.1.trans (by decide)

/-- Includes the largest residual threshold 62 in the short-window menu. -/
theorem shortRoom (hj : j < 26) (hi : i.val < 6) {R : ℕ} (hr : R ≤ 62) :
    4*(R : ℤ) ≤ (short hj hi).width * size (short hj hi).depth := by
  exact le_trans (b := (512:ℤ)) (by omega) (shortBounds ⟨j,hj⟩ ⟨i.val,hi⟩).2.2.1

private theorem tailSpace : ∀ h : Fin 5, 58 * size h.val ≤ 1024 := by decide +kernel

def tailWindow (hj : j < 26) (hi : 58 ≤ i.val+1) {h : ℕ} (hh : h ≤ 4) : WindowPlan j i where
  offset := 0
  width := 58
  depth := h
  left := le_rfl
  inside := by decide
  right := by omega
  time := by omega
  space := tailSpace ⟨h,by omega⟩

theorem tailLimit (hj : j < 26) (hi : 58 ≤ i.val+1) {h : ℕ} (hh : h ≤ 4) :
    (tailWindow hj hi hh).depth ≤ 11 := hh.trans (by decide)

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)

/-- Compress the union of long-gap events before taking probabilities. The same
start works for every admissible depth of the width-58 window. -/
theorem tailCovered {n : ℕ} {k : Fin 3} {b : Bucket n} {r : Ticket} (hj : j < 26)
    (e : ∃ i : Fin 63, 58 ≤ i.val+1 ∧ lengthEvent j i k n b r) :
    ∃ y ∈ starts 57, ∀ h : ℕ, h ≤ 4 →
      Survives (frameHere (firstFrame k r j) y) (Event.tapes k b) (j+12) h 58 := by
  obtain ⟨i,hi,event⟩ := e
  obtain ⟨y,hy,v⟩ := pieces j i k r b event
  unfold starts at hy
  obtain ⟨yl,yu⟩ := mem_Icc.mp hy
  unfold starts
  refine ⟨y,mem_Icc.mpr ⟨yl,?_⟩,?_⟩
  · change y ≤ 2048 - ((57 : ℤ)+1)
    omega
  intro h hh
  simpa only [add_zero] using
    (central (o := 0) (w := 58) (h := h) le_rfl (by decide) (by omega)
      (by omega) (tailSpace ⟨h,by omega⟩) v)

#print axioms tailCovered
#print axioms shortLimit
#print axioms shortRoom
#print axioms tailLimit
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
