import Uniform2754IncompleteWaveAcceptDraw
import Uniform2754IncompleteWaveCentralFee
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
open _root_.Uniform2754.IncompleteSlots (classes)
open _root_.Uniform2754.IncompleteSlots.Policy (Stock width orderedClasses)

def Stocked (c : Capacity) (inner : Bool) (i t q p : ℕ)
    (fit : Fits n) (A : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0) : Prop :=
  let z := _root_.Uniform2754.IncompleteSlots.shape c inner i t q p
  ∃ s : Stock, s.map Prod.fst = classes inner i z.1 z.2.2 ∧
    _root_.Uniform2754.IncompleteSlots.Policy.names s ≤ q ∧
    z.2.1 ≤ (width s : ℤ) ∧ Ready fit i inner s (if inner then 3 else 2) A k

theorem Stocked.draw {c : Capacity} {inner : Bool} {i t q p : ℕ}
    {fit : Fits n} {A : Finset (Fin n)} {k : Finset (Fin n) → ℚ≥0}
    (h : Stocked c inner i t q p fit A k) (pen : ℚ≥0) :
    1 ≤ (bands c pen inner i t q p).draw fit A k := by
  let z := _root_.Uniform2754.IncompleteSlots.shape c inner i t q p
  have limit : z.1 ≤ 8 := by
    simp only [z,_root_.Uniform2754.IncompleteSlots.shape]
    split_ifs <;> simp
  obtain ⟨s,layout,budget,enough,ready⟩ := h
  have order := orderedClasses inner i _ z.2.2 limit
  rw [←layout,List.pairwise_map] at order
  simp only [bands,←layout]
  exact (planAccept pen s z.2.1 q order budget enough).draw ready

#print axioms Stocked.draw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
