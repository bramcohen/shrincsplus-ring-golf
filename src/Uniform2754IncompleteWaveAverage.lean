import Uniform2754IncompleteWaveProjection
import Uniform2754IncompleteWaveCover
import Uniform2754IncompleteTerminalDraw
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
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
variable {B : ℕ} {s : Finset (Fin n)} {k : Fin 3}

abbrev Table (s : Finset (Fin n)) :=
  MaskRow s → MaskRow s → MaskRow s → MaskRow s → EndRow s → ℚ

def mean (s : Finset (Fin n)) (f : Table s) :=
  midMean (fun a => maskMean (fun v => maskMean (fun m => maskMean (fun l =>
    avg (f a v m l)))))

def sample (s : Finset (Fin n)) (f : Table s) (d : DrawRanks n) :=
  f (compare7 s d) (compare8 s d) (compare9 s d) (compare10 s d) (guardColumn s d)

structure Layout (k : Fin 3) (B : ℕ) (s : Finset (Fin n)) where
  w : Finset (Fin n) → Shape n → Table s
  nn : ∀ L ⊆ s, ∀ e ∈ inventory B s, ∀ a v m l z, 0 ≤ w L e a v m l z
  valid : ∀ L ⊆ s, ∀ e ∈ inventory B s, ∀ a v m l z, w L e a v m l z ≠ 0 → Late e L
  covers : ∀ e ∈ inventory B s, ∀ a v m l z, realized k B s e a v m l z →
    1 ≤ ∑ L ∈ s.powerset, w L e a v m l z
  paid : ∀ L ⊆ s, mean s (fun a v m l z =>
    ∑ e ∈ inventory B s, turnsFee s e * w L e a v m l z) ≤ (bill B (s.card-L.card) L.card : ℚ)

def Layout.allocation (h : Layout k B s) (branch : B = 28 ∨ B = 32)
    (mid : Matches spec28 midCode) (last : Matches spec32 lastCode) : Allocation k B s where
  weight L e := avg (sample s (h.w L e))
  nn L sub e he := by
    unfold avg
    exact div_nonneg (sum_nonneg (fun _ _ => h.nn L sub e he _ _ _ _ _)) (by positivity)
  valid L sub e he nz := by
    by_contra bad
    apply nz
    have eq (d : DrawRanks n) : sample s (h.w L e) d = 0 :=
      Classical.byContradiction fun ne => bad (h.valid L sub e he _ _ _ _ _ ne)
    simp [avg,eq]
  covers e he := by
    rw [probability,←avgOver s.powerset (fun d L => sample s (h.w L e) d)]
    apply avgMono
    intro d
    unfold Masks.ind
    split
    · rename_i sel
      exact h.covers e he _ _ _ _ _ (selectedRealized branch sel)
    exact sum_nonneg fun L m => h.nn L (mem_powerset.mp m) e he _ _ _ _ _
  paid L sub := by
    have p := h.paid L sub
    unfold mean at p
    rw [←fourLaw mid last s (fun a v m l z =>
      ∑ e ∈ inventory B s, turnsFee s e * h.w L e a v m l z),avgOver] at p
    simp only [avgTimes] at p
    exact p

#print axioms Layout.allocation
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
