import Uniform2754IncompleteWaveResidue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteCapLink (ReadAt)

def occupied (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (l : ℤ) (w : ℕ) :=
  (Ico l (l+w)).filter (f.blocked p t h)

theorem windowTotal (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (l : ℤ) (w : ℕ) :
    (occupied f p t h l w).card + (residue f p t h l w).card = w := by
  rw [occupied,residue,card_filter_add_card_filter_not]
  simp

def outerAllowance (t : ℕ) :=
  if t ≤ 34 then (capacity28 28 (t+11) 1024 + 1) / 2
  else if t = 35 then capacity28 28 45 512 else 0

theorem outerWindow (small : n ≤ 28) (lo : 29 ≤ t) (up : t ≤ 36)
    (j : Joined p (46-t) t f.site) (miss : ¬Visited p t f.site) :
    if t ≤ 34 then
      2 * (512 - outerAllowance t) ≤ (occupied f p t 11 0 1024).card
    else 512 - outerAllowance t ≤ (occupied f p t 10 0 512).card := by
  unfold outerAllowance
  by_cases ht : t ≤ 34
  · simp only [if_pos ht]
    have r := residueLe (h:=11) small j miss 0 1024 (by decide) (by decide)
      (by unfold ReadAt; omega)
    have c := windowTotal f p t 11 0 1024
    omega
  simp only [if_neg ht]
  have c := windowTotal f p t 10 0 512
  rcases (show t = 35 ∨ t = 36 by omega) with rfl | rfl
  · have r := residueLe (h:=10) small j miss 0 512 (by decide) (by decide)
      (by unfold ReadAt; omega)
    rw [if_pos rfl]
    change (residue f p 35 10 0 512).card ≤ capacity28 28 45 512 at r
    omega
  have r := residueLast j miss 0 512 (by decide) (by decide)
  change residue f p 36 10 0 512 = ∅ at r
  rw [r,card_empty] at c
  rw [Nat.add_zero] at c
  simp [c]

theorem innerWindow (small : n ≤ 28) (lo : 29 ≤ t) (up : t ≤ 35)
    (j : Joined p (46-t) t f.site) (miss : ¬Visited p t f.site) :
    256 - capacity28 28 (t+10) 256 ≤ (occupied f p t 10 512 256).card := by
  have r := residueLe (h:=10) small j miss 512 256 (by decide) (by decide)
    (by unfold ReadAt; omega)
  have c := windowTotal f p t 10 512 256
  omega

#print axioms outerWindow
#print axioms innerWindow
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
