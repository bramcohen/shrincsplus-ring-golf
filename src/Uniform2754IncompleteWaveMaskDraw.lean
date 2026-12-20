import Uniform2754IncompleteWaveSlotDraw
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
open _root_.Uniform2754.IncompleteSlots (slotsOf)

theorem maskDraw (c : Capacity) (b q : ℕ) (pen : ℚ≥0) (good : Bool)
    (L : List ℕ) (a : ℕ) (fit : Fits n) (A : Finset (Fin n))
    (safe : List ℕ → Finset (Fin n) → Prop) (start : safe [] ∅)
    (step : ∀ pre i R, L = pre ++ (i::R) → ∀ X ⊆ A, safe R X →
      SlotReady c pen good (i+1) (b+i+1) q (a+X.card) fit (A \ X)
        (fun Y => if safe (i::R) (X ∪ Y) then 1 else 0))
    (k : Finset (Fin n) → ℚ≥0) (done : ∀ X ⊆ A, safe L X → 1 ≤ k X) :
    1 ≤ (maskScheme (fun i p => slotScheme c pen good (i+1) (b+i+1) q p) L a).draw fit A k := by
  induction L generalizing k with
  | nil => exact done ∅ (empty_subset A) start
  | cons i L ih =>
    rw [maskScheme,Scheme.draw]
    apply ih (fun pre j R eq => step (i::pre) j R (congrArg (List.cons i) eq))
    intro X sub hx
    have cover := (step [] i L rfl X sub hx).draw
    refine cover.trans (Scheme.drawMono _ _ _ _ _ ?_)
    intro Y ys
    split
    next h => exact done _ (union_subset sub (ys.trans sdiff_subset)) h
    exact zero_le

#print axioms maskDraw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
