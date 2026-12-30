import Uniform2752LargeSweepAligned

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {X : Type}

/-- One row of the incoming table. A is the vector of prices of
this source root, indexed by age and position. -/
structure MarkerRow (X : Type) where
  S : Finset X
  d : X → Leg
  x : X → ℕ
  A : ℕ → ℕ → ℚ
  pos : ∀ i j, 0 ≤ A i j
  one : ∀ y ∈ S, ∀ w ∈ S, (d y).delta ≠ 0 → (d w).delta ≠ 0 →
    (d y).lag = (d w).lag → x y = x w → y = w

def MarkerRow.aligned (v : MarkerRow X) (p : Path) (a n z : ℕ) : Prop :=
  ∀ y ∈ v.S, (v.d y).delta ≠ 0 →
    ((v.d y).lag+2 ≤ n ∧ n ≤ (v.d y).lag+9 ∧ v.x y ≤ 2^(n-(v.d y).lag-2)) ∧
    framedSource p a n (v.x y) (v.d y) ∧
    (v.d y).dst % 2049 = ((p.site (a+(n-9))).val * 512 + z) % 2049

def MarkerRow.cost (v : MarkerRow X) (n : ℕ) :=
  ∑ y ∈ v.S, v.A (n-(v.d y).lag-2) (v.x y) * (v.d y).delta

def rowsJ (w : ℕ → MarkerRow X) (n : ℕ) := markerJ (w n).A n

theorem price_suffix_row (w : ℕ → MarkerRow X) (p : Path) (t k i z : ℕ)
    (hi : i < k) (frame : (w (i+10)).aligned p (t+(k-(i+1))) (i+10) z) :
    (w (i+10)).cost (i+10) ≤ suffixCell (rowsJ w) i (bitWord p t k % 2^(i+1)) z := by
  let v := w (i+10)
  refine marker_sum v.S v.d v.x (i+10) _ v.A v.pos
    (fun y hy h => (frame y hy h).1) ?_ v.one
  intro y hy h
  obtain ⟨_,src,dest⟩ := frame y hy h
  rw [show t+(k-(i+1))+(i+10-9)=t+k by omega] at dest
  exact aligned_strip p t k i z _ _ hi dest src h

theorem price_nine (w : ℕ → MarkerRow X) (p : Path) (a z : ℕ)
    (hz : z < 2049) (frame : (w 9).aligned p a 9 z) :
    (w 9).cost 9 ≤ suffixStart (rowsJ w) true z := by
  let v := w 9
  have bound : v.cost 9 ≤ rowsJ w 9 (rewind z (outerShift p a 9)) := by
    refine marker_sum v.S v.d v.x 9 _ v.A v.pos
      (fun y hy h => (frame y hy h).1) ?_ v.one
    intro y hy h
    obtain ⟨_,⟨base,hs,hb⟩,hd⟩ := frame y hy h
    exact (v.d y).strip hs hb hd h
  apply bound.trans
  simp only [suffixStart,if_true,outerShift]
  split
  · exact le_max_right _ _
  · rw [show rewind z 0 = z by simp [rewind,Nat.mod_eq_of_lt hz]]
    exact le_max_left _ _

theorem price_rows (w : ℕ → MarkerRow X) (p : Path) (t k z : ℕ)
    (guard : Bool) (M : ℚ) (hz : z < 2049)
    (nine : guard = true → (w 9).aligned p (t+k) 9 z)
    (frames : ∀ i < k, (w (i+10)).aligned p (t+(k-(i+1))) (i+10) z)
    (table : ∀ j < 2^k, suffixTable (rowsJ w) guard z k j ≤ M) :
    (if guard then (w 9).cost 9 else 0) +
      ∑ i ∈ range k, (w (i+10)).cost (i+10) ≤ M := by
  refine suffix_upper (rowsJ w) guard z k (bitWord p t k) _ M
    (fun i => (w (i+10)).cost (i+10)) ?_ (fun i hi => price_suffix_row w p t k i z hi
      (frames i hi)) table
  cases guard
  · exact le_rfl
  · exact price_nine w p (t+k) z hz (nine rfl)

#print axioms price_rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
