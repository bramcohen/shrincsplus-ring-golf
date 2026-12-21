import Uniform2754OrderedPatchedApply
import Uniform2754OrderedNearRows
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


namespace Conditional



def stoppedBudget (k : Fin 3) (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (st : Fin n → Paired.Status) (date : Fin n → ℤ) (inner : Fin n),
    LivePacket k A (routeOf k z) p.val M st date inner →
    ∃ (x : Ticket) (R : ∀ g : List Tile, (Fin g.length ↪ Fin n) → ℚ),
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∀ f, 0 ≤ R g f ∧ ∀ i : Fin g.length, i.val = g.length-1 →
          switched p B z s x (pinSets p.val z A g f) (f i) (g.get i).1 ≤ R g f) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∑ f, markers (p.val+1) (4*B-(p.val+1)) st g f * R g f) ≤ V st


theorem stoppedPaid {V : (Fin n → Paired.Status) → ℚ} {w : Fin 11} {c : ℕ}
    (lo : 26 ≤ 4*w.val+c) (hi : 4*w.val+c < 32) (hc : c < 4) (short : m.val < 8)
    (h : stoppedBudget k n ⟨4*w.val+c,by omega⟩ (w.val+1) m V) :
    Native.Paid k n w c (uncharged S (4*w.val+c) m) V := by
  intro z s A T M st date inner packet sub
  let : Nonempty (Core k) := ⟨z⟩
  obtain ⟨x,R,dom,price⟩ := h z s A M st date inner packet
  have nn (a : Fin n) : 0 ≤ M a := (Nat.cast_nonneg _).trans (packet.stage a).mass
  have pos : 0 ≤ (∏ a, M a) / (Fintype.card (Fin n → Core k) : ℚ) :=
    div_nonneg (prod_nonneg (fun a _ => nn a)) (Nat.cast_nonneg _)
  refine (fixed_split hi short z s T (w.val+1) S).trans ?_
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card (Fin n → Core k))).mp
  rw [←div_mul_eq_mul_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price pos)
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro g hg
  have route := List.mem_toFinset.mp hg
  obtain ⟨len,legal⟩ := Cover.route_bounds (min_le_left _ _) route
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro f _
  let i : Fin g.length := ⟨g.length-1,by omega⟩
  have edge := (Cover.rightTile (min_le_left _ _) route i).mpr (by unfold i;dsimp;omega)
  have bnd := (legal _ (List.get_mem g i)).1
  have u := markedMass (g:=g) (lag:=4*(w.val+1)-(4*w.val+c+1)) packet z.1.isLt
    (by omega) (by omega) (by omega) (by omega) (fun b : Fin g.length => by
      have r := (legal _ (List.get_mem g b)).1
      omega) f
  refine (alternative (B:=w.val+1) (s:=s) (m:=m) (S:=S) ⟨4*w.val+c,by omega⟩ f i packet sub
    (by change 4*w.val+c+1+(g.get i).1 < 44;omega) edge (by change 4*w.val+c < 4*(w.val+1);omega) (by omega) x).trans ?_
  refine (mul_le_mul_of_nonneg_left ((dom g hg f).2 i rfl) (by unfold mass;positivity)).trans
    ((mul_le_mul_of_nonneg_right u (dom g hg f).1).trans_eq ?_)
  unfold markers
  try dsimp only
  ring
#print axioms stoppedPaid
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
