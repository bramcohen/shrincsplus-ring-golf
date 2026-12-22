import Uniform2754IncompleteD1SevenLimit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false
set_option exponentiation.threshold 512

/-- Unmarked centers with either no retired mark or a single date-five mark. -/
def sixInput (k m : ℕ) : State :=
  ⟨k,0,m.testBit 0,8,7,⟨[],if m.testBit 1 then [2] else []⟩⟩

def sixEntry (data k m a : ℕ) := (data >>> ((12*k+3*m+a)*320)) % 2^320

def sixRowOK (r : Row) (data k : ℕ) :=
  (List.range 4).all fun m => (List.range 3).all fun a =>
    sixEntry data k m a == youngStep r 6 (sevenEnd r) (sixInput k m) a

def sixReady (r : Row) (data : ℕ) :=
  ∀ k ≤ 30, sixRowOK r data k = true

def sixMode (s : State) :=
  s.pending.toNat + (if s.marks.retired = [] then 0 else 2)

def sevenCached (r : Row) (data : ℕ) (s : State) (a : ℕ) :=
  if 2 < a then 0 else
  if s.center ≤ 30 ∧ s.count = 0 ∧ s.flags = 8 ∧ s.group = 7 ∧
      s.marks.active = [] ∧ (s.marks.retired = [] ∨ s.marks.retired = [2]) then
    sixEntry data s.center (sixMode s) a
  else youngStep r 6 (sevenEnd r) s a

def fastSeven (r : Row) (data : ℕ) := youngStep r 5 (sevenCached r data)

theorem sixModeEq (s : State) (h : s.count = 0 ∧ s.flags = 8 ∧ s.group = 7 ∧
      s.marks.active = [] ∧ (s.marks.retired = [] ∨ s.marks.retired = [2])) :
    sixMode s < 4 ∧ sixInput s.center (sixMode s) = s := by
  obtain ⟨k,c,p,f,g,⟨xs,ys⟩⟩ := s
  dsimp only at h
  obtain ⟨rfl,rfl,rfl,rfl,h⟩ := h
  rcases h with rfl|rfl <;> cases p <;> simp [sixMode] <;> rfl

theorem sevenCachedEq {r : Row} {data : ℕ} (ok : sixReady r data) :
    sevenCached r data = youngStep r 6 (sevenEnd r) := by
  funext s a
  rw [sevenCached]
  split
  · rename_i hi
    have stop : ∀ m i, 0 < i → sevenEnd r m i = 0 := by
      intro m i le
      simp [sevenEnd,le.ne']
    exact (youngLimit stop r 6 s a hi).symm
  rename_i ha
  split
  · rename_i h
    obtain ⟨lt,eq⟩ := sixModeEq s h.2
    have row := ok s.center h.1
    simp only [sixRowOK,List.all_eq_true,List.mem_range,beq_iff_eq] at row
    simpa only [eq] using row (sixMode s) lt a (by omega)
  rfl

theorem fastSevenEq {r : Row} {data : ℕ} (ok : sixReady r data) :
    fastSeven r data = sevenKernel r := by
  rw [fastSeven,sevenCachedEq ok]
  rfl

#print axioms fastSevenEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
