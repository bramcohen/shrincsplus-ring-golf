import Uniform2754IncompleteTerminalMask
import Uniform2754IncompleteTerminalLists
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial.EndWord

def encode (f : ℕ → Bool) := ∑ i ∈ range 4, if f i then 2^i else 0

theorem encodeBit (f : ℕ → Bool) {j : ℕ} (hj : j < 4) :
    (encode f).testBit j = f j := by
  have h : ∀ a b c d : Bool, ∀ i : Fin 4,
      ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
        (if d then 8 else 0) : ℕ).testBit i.val =
        (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d) := by
    decide +kernel
  have e := h (f 0) (f 1) (f 2) (f 3) ⟨j,hj⟩
  interval_cases j <;> simpa [encode,sum_range_succ] using e

theorem byRun {x : Ticket} {u : Run} {w j : ℕ} (hw : w < 11) (hj : j < 4)
    (m : Models (Event.path k x) (Event.path k r) (4*w) u) :
    (tableMask u (physicalMask w r x)).testBit j = false ↔ directBit k r x (4*w+j) := by
  have lim : physicalMask w r x < 16 := by
    simp only [physicalMask,dif_pos hw]
    exact _root_.Uniform2754.IncompleteLaw.cmpMask_lt _ _
  rw [←runMasks u m.1 lim,← maskHit k r x hw hj,m.2 j hj]
  exact iff_of_eq (congrArg (· = false)
    (encodeBit (fun i => fails (u.atSlot i) ((physicalMask w r x).testBit i)) hj))

theorem commonFailure {w j : ℕ} (lo : B ≤ 4*w) (hw : w < 11) (hj : j < 4)
    (u : s → Run) (m : ∀ i : s, Models (Event.path k (b i.val)) (Event.path k r) (4*w) (u i)) :
    missed B k r b s (4*w+j) ↔
      ∀ i : s, (tableMask (u i) (physicalMask w r (b i.val))).testBit j = true := by
  constructor
  · intro miss i
    exact Bool.eq_true_of_not_eq_false (fun e =>
      miss.2.2 ⟨i.val,i.property,(byRun hw hj (m i)).mp e⟩)
  intro all
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨i,hi,d⟩
  exact (by decide : true ≠ false) ((all ⟨i,hi⟩).symm.trans ((byRun hw hj (m ⟨i,hi⟩)).mpr d))

#print axioms commonFailure
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
