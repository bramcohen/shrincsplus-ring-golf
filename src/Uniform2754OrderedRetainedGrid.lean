import Uniform2754OrderedConditionalPrice
import Uniform2754OrderedNearRows
import Uniform2754OrderedPatchedApply
import Uniform2754OrderedCellsPaid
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

open Reentry.Partial.Ordered
variable {lag : ℕ}

def unusedCredit {d : ℕ} (st : Fin n → Paired.Status) (f : Fin d ↪ Fin n) : ℚ :=
  ∏ a, if a ∈ univ.image f then (1:ℚ) else (OrbitLimits.Suffix.AnyCut.Forest.credit (st a):ℚ)

theorem retainedMass (packet : LivePacket k A (routeOf k z) j M st date inner)
    (hw : ((routeOf k z).site 0).val < Event.width k)
    (lo : 27 ≤ j+1) (hi : j+1 ≤ 32) (hl : lag ≤ 3)
    (short : g.length ≤ 10) (legal : ∀ b, (g.get b).1+2 ≤ g.length)
    (f : Fin g.length ↪ Fin n) :
    mass (pinSets j z A g f) * unusedCredit st f ≤
      ((∏ a, M a) * ∏ i, sliceFee (j+1) lag g.length (st (f i))) /
      Fintype.card (Fin n → Core k) := by
  let W := fun a => sliceFee (j+1) lag g.length (st a)
  let C := fun a => if a ∈ univ.image f then W a else 1
  let U := pinSets j z A g f
  let R (a : Fin n) := if a ∈ univ.image f then (1:ℚ)
    else (OrbitLimits.Suffix.AnyCut.Forest.credit (st a):ℚ)
  have bound (a : Fin n) : ((U a).card:ℚ) * R a ≤ M a * C a := by
    unfold C R
    split
    next h =>
      rw [mul_one]
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have limit := legal i
      apply sparseCount (p:=routeOf k) (d:=j+1+(g.get i).1)
      exact markedSlice (x:=(g.get i).2) hw (packet.stage _) (filter_subset ..)
        lo (by omega) limit short hl (fun v hv => (mem_filter.mp hv).2 i rfl)
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (show U a ⊆ A a from filter_subset ..)))
      (Nat.cast_nonneg _)).trans (packet.stage a).size
  have chars : (∏ a, C a) = ∏ i, W (f i) := by
    rw [←prod_subset (subset_univ (univ.image f)) (fun a _ h => if_neg h),
        prod_image f.injective.injOn]
    exact prod_congr rfl fun i hi => if_pos (mem_image_of_mem f hi)
  unfold mass unusedCredit
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fintype.card_piFinset,Nat.cast_prod,←chars,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod _ (fun a _ => bound a)
  intro a _
  unfold R
  split <;> positivity
#print axioms retainedMass
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve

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



def retainedBudget (k : Fin 3) (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (st : Fin n → Paired.Status) (date : Fin n → ℤ) (inner : Fin n),
    LivePacket k A (routeOf k z) p.val M st date inner →
    ∃ (x : Ticket) (R : ∀ g : List Tile, (Fin g.length ↪ Fin n) → ℚ),
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∀ f, 0 ≤ R g f ∧ ∀ i : Fin g.length, i.val = g.length-1 →
          switched p B z s x (pinSets p.val z A g f) (f i) (g.get i).1 ≤ unusedCredit st f * R g f) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∑ f, markers (p.val+1) (4*B-(p.val+1)) st g f * R g f) ≤ V st


theorem retainedPaid {V : (Fin n → Paired.Status) → ℚ} {w : Fin 11} {c : ℕ}
    (lo : 26 ≤ 4*w.val+c) (hi : 4*w.val+c < 32) (hc : c < 4) (short : m.val < 8)
    (h : retainedBudget k n ⟨4*w.val+c,by omega⟩ (w.val+1) m V) :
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
  have u := retainedMass (g:=g) (lag:=4*(w.val+1)-(4*w.val+c+1)) packet z.1.isLt
    (by omega) (by omega) (by omega) (by omega) (fun b : Fin g.length => by
      have r := (legal _ (List.get_mem g b)).1
      omega) f
  refine (alternative (B:=w.val+1) (s:=s) (m:=m) (S:=S) ⟨4*w.val+c,by omega⟩ f i packet sub
    (by change 4*w.val+c+1+(g.get i).1 < 44;omega) edge (by change 4*w.val+c < 4*(w.val+1);omega) (by omega) x).trans ?_
  refine (mul_le_mul_of_nonneg_left ((dom g hg f).2 i rfl) (by unfold mass;positivity)).trans
    (le_trans (le_of_eq (mul_assoc _ _ _).symm) ((mul_le_mul_of_nonneg_right u (dom g hg f).1).trans_eq ?_))
  unfold markers
  try dsimp only
  ring
#print axioms retainedPaid
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve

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


open _root_.Uniform2754.OrderedMenu


def retainedRoute (k : Fin 3) (e : ℕ) (p : Fin 44) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=p.val ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    Conditional.retainedBudget k (e+1) p (b.val+1) m V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e p.val * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20

theorem net_of_retained (S : Schedule)
    (early : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      p.val < 32 → retainedRoute k e p m)
    (late : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → GridFit k e p m) : NetPriced := by
  refine net_of_grid S ?_ late
  intro k e j m hc ho hj
  obtain ⟨b,c,V,Q,eq,lt,nn,r,grid,last,fit⟩ :=
    early k e ⟨j,by omega⟩ m hc ho hj
  change 4*b.val+c=j at eq
  subst j
  have short := short_menu k (e+1) (4*b.val+c) m hc ho
  have lo : 26 ≤ 4*b.val+c := by
    rcases hc.1 with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
  exact early_grid_net ⟨b,c,V,Q,rfl,lt,nn,Conditional.retainedPaid lo hj lt short r,grid,last,fit⟩
#print axioms net_of_retained
end
end Uniform2754.PriceBridge.OrderedReserve
