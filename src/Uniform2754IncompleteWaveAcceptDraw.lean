import Uniform2754IncompleteWaveReady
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
open _root_.Uniform2754.IncompleteSlots.Policy (Stock)

theorem choicesDraw (fit : Fits n) (u : ℕ → Scheme) (a : ℕ)
    (A : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0) :
    (choices u a).draw fit A k = ∑ m ∈ range a, (u m).draw fit A k := by
  induction a with
  | zero => simp [choices,Scheme.draw]
  | succ a ih => rw [choices,Scheme.draw,ih,sum_range_succ]

theorem Accept.draw {u : Plan} {s : Stock} (accept : Accept u s)
    {fit : Fits n} {i d : ℕ} {inner : Bool} {A : Finset (Fin n)}
    {k : Finset (Fin n) → ℚ≥0} (h : Ready fit i inner s d A k) :
    1 ≤ (u.compile i inner d).draw fit A k := by
  induction accept generalizing d A k with
  | grant => exact h.skip
  | split s v pos enough => exact enough.trans (h.spreadLe v)
  | @take w a m top s next fits listed tail ih =>
    obtain ⟨V,sub,size,ready⟩ := h
    obtain ⟨X,hx,eq⟩ := exists_subset_card_eq (show m ≤ V.card by omega)
    obtain ⟨ok,rest⟩ := ready X hx
    rw [eq] at ok
    rw [Plan.compile,choicesDraw]
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le)
      (mem_range.mpr (Nat.lt_succ_of_le listed)))
    rw [Scheme.draw]
    exact le_trans (ih rest) (testDraw fit _ A X _ (hx.trans sub) ok)

#print axioms Accept.draw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
