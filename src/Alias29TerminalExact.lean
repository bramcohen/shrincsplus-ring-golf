import Alias29IntegerCap
import Alias29PointLink
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29 Radix
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000
def Count.loc (s : Count) := Integer.tagKey s.k s.x s.y s.z s.tx s.ty s.tz
def Count.fits (s : Count) :=
  s.k<32 ∧ s.x<32 ∧ s.y<32 ∧ s.z<32 ∧ s.tx<2 ∧ s.ty<2 ∧ s.tz<2
theorem inspectLoc {s : Count} (h : s.fits) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    Integer.unfoldKey f s.loc = f s.k s.x s.y s.z s.tx s.ty s.tz := by
  unfold Count.fits at h
  unfold Count.loc Integer.tagKey Integer.unfoldKey
  congr 1 <;> omega
theorem canonEq {α : Type} (x : ℕ) (f : ℕ → α) : FastRows.canon x f = f x := by
  cases x <;> rfl
theorem fitsOverlay {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
    {b : ℕ} (o : Overlay b g) (hq : Fintype.card H ≤ 28) : o.count.fits := by
  have h (t : Finset H) : t.card < 32 := (Finset.card_le_univ t).trans_lt (by omega)
  exact ⟨h _,h _,h _,h _,Nat.lt_succ_of_le o.oneX,Nat.lt_succ_of_le o.oneY,Nat.lt_succ_of_le o.oneZ⟩
theorem stopValue (q : ℕ) (s : Count) (hs : s.fits) (hz : s.tz ≤ s.z)
    (i : ℕ) (hi : i ≤ 65) :
    endPrice q unitScale s i ≤ unitScale * dyad
        (unpack Integer.B (Integer.stopAt q s.loc) i) := by
  unfold Integer.stopAt
  rw [inspectLoc hs]
  simp only [canonEq]
  rw [Integer.readTerminal _ _ _ _ _ _ _ (by decide) hz (Nat.lt_succ_of_le hi),mul_comm unitScale,←div_le_iff₀ scalePos]
  exact pointLink _ _ _
#print axioms stopValue
end
end Short2755.Primary.RootGame.Alias29.Reentry
