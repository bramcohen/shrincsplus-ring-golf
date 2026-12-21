import Uniform2754OrderedLaneRows
import Uniform2754OrderedKeptShapes
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch



open Paired.Forest.Single Paired.Forest.Single.Prefix


open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}


open Return.OrbitBill

open _root_.Uniform2754.OrderedAssign
open _root_.Uniform2754.OrderedAssign.Placement (Places Box base volume rows)
variable {g : List Tile} {lag : ℕ}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)

/-- All suffix rows for one template and owner assignment, with the same
lag to the end of the current four-turn word. -/
def joined (S : Schedule) (j B : ℕ) (m : Fin 9) (z : Core k) (s : Ranks (Fin n))
    (T : Fin n → Finset (Core k)) (g : List Tile) (f : Fin g.length ↪ Fin n) (Q : ℚ) :=
  ∃ r : ℕ, ∃ R : Fin r → LaneRow k z j (4*B-(j+1)) g,
    (∀ y, selectedCost j B z s T (uncharged S j m) g f y ≤ ∑ i, (R i).due y) ∧
    (∑ i, (R i).price) ≤ Q

def invoiced (S : Schedule) (k : Fin 3) (n j B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) : Prop :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A T : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (st : Fin n → Paired.Status) (d : Fin n → ℤ) (inner : Fin n),
    LivePacket k A (routeOf k z) j M st d inner → (∀ a, T a ⊆ A a) →
    ∃ Q : ∀ g : List Tile, (Fin g.length ↪ Fin n) → ℚ,
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3),
        ∀ f, joined S j B m z s T g f (Q g f)) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3),
        ∑ f, Q g f) ≤ (∏ a, M a)*V st

theorem paid_rows {V : (Fin n → Paired.Status) → ℚ} {w : Fin 11} {c : ℕ}
    (hj : 4*w.val+c < 32) (short : m.val < 8)
    (h : invoiced S k n (4*w.val+c) (w.val+1) m V) :
    Native.Paid k n w c (uncharged S (4*w.val+c) m) V := by
  intro z s A T M st d inner packet sub
  obtain ⟨Q,ok,budget⟩ := h z s A T M st d inner packet sub
  refine (fixed_split hj short z s T (w.val+1) S).trans (le_trans ?_ budget)
  apply sum_le_sum
  intro g hg
  apply sum_le_sum
  intro f _
  obtain ⟨r,R,dom,price⟩ := ok g hg f
  exact (LaneRow.aggregate univ R hj short hg f _ dom).trans price
#print axioms paid_rows
end
end Uniform2754.PriceBridge.OrderedReserve
