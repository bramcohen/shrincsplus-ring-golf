import Uniform2754HighSourceOrbitFirstMiddle

/-! Central windows shared by the interval calculation for lengths three through 57.
The left side takes the floor of half the unused width. The reflected side takes the ceiling. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

structure Band where
  lo : ℕ
  hi : ℕ
  width : ℕ
  depth : ℕ

def band (m : ℕ) : Band :=
  if m ≤ 4 then ⟨m,m,m,8⟩
  else if m ≤ 8 then ⟨m,m,m,7⟩
  else if m = 9 then ⟨9,9,8,7⟩
  else if m = 10 then ⟨10,10,10,6⟩
  else if m ≤ 12 then ⟨11,12,11,6⟩
  else if m ≤ 15 then ⟨13,15,13,6⟩
  else if m ≤ 19 then ⟨16,19,16,6⟩
  else if m ≤ 23 then ⟨20,23,20,5⟩
  else if m ≤ 28 then ⟨24,28,24,5⟩
  else if m ≤ 34 then ⟨29,34,29,5⟩
  else if m ≤ 40 then ⟨35,40,32,5⟩
  else if m ≤ 45 then ⟨41,45,32,5⟩
  else if m ≤ 50 then ⟨46,50,32,5⟩
  else if m ≤ 54 then ⟨51,54,32,5⟩
  else ⟨55,57,32,5⟩

def Band.Fits (b : Band) (m : ℕ) : Prop :=
  0 < b.width ∧ b.width ≤ b.lo ∧ b.lo ≤ m ∧ m ≤ b.hi ∧ b.depth ≤ 8 ∧
    (b.width : ℤ) * size b.depth ≤ 1024

instance (b : Band) (m : ℕ) : Decidable (b.Fits m) := by unfold Band.Fits; infer_instance

set_option maxRecDepth 5000 in
theorem fits : ∀ i : Fin 63, 3 ≤ i.val+1 → i.val+1 ≤ 57 → (band (i.val+1)).Fits (i.val+1) := by
  decide +kernel

variable {j : ℕ} {i : Fin 63} {b : Band}

def window (hj : j < 26) (h : b.Fits (i.val+1)) : WindowPlan j i where
  offset := ((i.val+1-b.width)/2 : ℕ)
  width := b.width
  depth := b.depth
  left := by omega
  inside := by unfold Band.Fits at h; omega
  right := by unfold Band.Fits at h; omega
  time := by unfold Band.Fits at h; omega
  space := h.2.2.2.2.2

theorem depth (hj : j < 26) (h : b.Fits (i.val+1)) : (window hj h).depth ≤ 11 := by
  exact h.2.2.2.2.1.trans (by decide)

/-- A single range of shifts covers both sides of every gap in the band. -/
theorem shifts (hj : j < 26) (h : b.Fits (i.val+1)) :
    let w := window hj h
    let reflected := (i.val+1 : ℤ) - w.width - w.offset
    (((b.lo-b.width)/2 : ℕ) : ℤ) ≤ w.offset ∧ w.offset ≤ reflected ∧
      reflected ≤ (((b.hi-b.width+1)/2 : ℕ) : ℤ) ∧
      reflected = (((i.val+1-b.width+1)/2 : ℕ) : ℤ) := by
  dsimp only [window]
  unfold Band.Fits at h
  omega

/-- Both side lengths fit the packed scan of length 2048 minus the band minimum.
The left and right gap parameters differ by one. -/
theorem endpoints (h : b.Fits (i.val+1)) {y : ℤ}
    (lo : 0 ≤ y) (hi : y ≤ 2048 - (i.val+1 : ℤ)) :
    let stop := 2048 - y - (i.val+1 : ℤ)
    let N : ℕ := 2048 - b.lo
    y ≤ N ∧ 0 ≤ stop ∧ stop ≤ N ∧
      (b.lo : ℤ)-1 ≤ i.val ∧ (i.val : ℤ) ≤ b.hi ∧
      (b.lo : ℤ)-1 ≤ (i.val+1 : ℤ) ∧ (i.val+1 : ℤ) ≤ b.hi := by
  dsimp only
  unfold Band.Fits at h
  omega

/-- The two separate sweeps at lengths seven through nine use exact shifts. -/
theorem separate (hj : j < 26) (lo : 7 ≤ i.val+1) (hi : i.val+1 ≤ 9) :
    let b := band (i.val+1)
    let w := window hj (fits i (by omega) (by omega))
    b.lo = i.val+1 ∧ b.hi = i.val+1 ∧
      w.offset = (((b.lo-b.width)/2 : ℕ) : ℤ) ∧
      (i.val+1 : ℤ)-w.width-w.offset = (((b.lo-b.width+1)/2 : ℕ) : ℤ) := by
  have eq : (band (i.val+1)).lo = i.val+1 ∧ (band (i.val+1)).hi = i.val+1 := by
    have cases : i.val+1 = 7 ∨ i.val+1 = 8 ∨ i.val+1 = 9 := by omega
    rcases cases with h|h|h <;> rw [h] <;> decide
  refine ⟨eq.1,eq.2,?_,?_⟩
  · rw [eq.1]
    rfl
  · rw [eq.1]
    exact (shifts hj (fits i (by omega) (by omega))).2.2.2

#print axioms endpoints
#print axioms separate
#print axioms fits
#print axioms depth
#print axioms shifts
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
