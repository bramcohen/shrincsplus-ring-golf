import Uniform2754OrderedNearBill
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

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


def routed (k : Fin 3) (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (st : Fin n → Paired.Status) (date : Fin n → ℤ) (inner : Fin n),
    LivePacket k A (routeOf k z) p.val M st date inner →
    ∃ x : Ticket, (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
      ∑ f : Fin g.length ↪ Fin n, nearBill p B z s A x g f) ≤
        ((∏ a, M a)*V st) / (Fintype.card (Fin n → Core k) : ℚ)

theorem routedPaid {V : (Fin n → Paired.Status) → ℚ} {w : Fin 11} {c : ℕ}
    (hj : 4*w.val+c < 32) (hc : c < 4) (short : m.val < 8)
    (h : routed k n ⟨4*w.val+c,by omega⟩ (w.val+1) m V) :
    Native.Paid k n w c (uncharged S (4*w.val+c) m) V := by
  intro z s A T M st date inner packet sub
  let : Nonempty (Core k) := ⟨z⟩
  obtain ⟨x,q⟩ := h z s A M st date inner packet
  refine (fixed_split hj short z s T (w.val+1) S).trans ?_
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card (Fin n → Core k))).mp
  refine le_trans ?_ q
  rw [sum_div]
  apply sum_le_sum
  intro g hg
  rw [sum_div]
  exact sum_le_sum fun f _ => nearPaid hj short (by omega) packet sub hg f x
#print axioms routedPaid
end
end Uniform2754.PriceBridge.OrderedReserve
