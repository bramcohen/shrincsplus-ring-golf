import Uniform2754HighSourceOrderedEventOrdExitRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


/-- Marker outcomes are a mask of days already resolved and a number
of companions to add to the free count at the next boundary. -/
abbrev Mark := Res × Fin 9

structure WindowRow where
  phase : Phase
  fee : Fin 4 → ℚ
  mass : Mark → ℚ

namespace WindowRow
variable (B : WindowRow) (k : Fin 3) (b : Fin 11) (q m : ℕ)

def plan (v : ℕ → ℚ) (a : Mark) : Plan :=
  ⟨B.phase,a.1,B.fee,a.2.val,v,q⟩

/-- At the forbidden block use exactly the free helpers. Adding
an away helper there can decrease survival. Later blocks may use
the larger population with q - max c m away slots. -/
def padded (v : ℕ → ℚ) (a : Mark) (c : ℕ) : ℚ :=
  (B.plan q v a).price k b (if B.phase = none then c + (q-max c m) else q-m) c

def quote (v : ℕ → ℚ) (c : ℕ) := ∑ a, B.mass a * B.padded k b q m v a c

structure Checked (u v : ℕ → ℚ) : Prop where
  nonneg : ∀ a, 0 ≤ B.mass a
  fees : ∀ i, 0 ≤ B.fee i ∧ B.fee i ≤ 1
  nn : ∀ i ≤ 16, 0 ≤ v i
  mono : ∀ i < 16, v i ≤ v (i+1)
  rows : ∀ c ≤ 16, B.quote k b q m v c ≤ u c

/-- Numeric comparison for the permitted number of free slots.
Marker events do not enter this comparison. -/
def Padding (v : ℕ → ℚ) : Prop :=
  ∀ c ≤ 16, ∀ n ≤ q, c ≤ n → n-c ≤ q-max c m →
    (B.phase ≠ none → n = q-m) → ∀ a,
    (B.plan q v a).price k b n c ≤ B.padded k b q m v a c

theorem valid {u v : ℕ → ℚ} (h : B.Checked k b q m u v)
    (a : Mark) {n : ℕ} (hn : n ≤ q) : (B.plan q v a).Valid n :=
  ⟨hn,h.fees,h.nn,h.mono⟩

#print axioms valid
end WindowRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
