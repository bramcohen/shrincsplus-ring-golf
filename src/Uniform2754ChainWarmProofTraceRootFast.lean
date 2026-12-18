import Uniform2754ChainWarmProofTraceLimited
import Uniform2754ChainWarmProofTraceRootPost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Forward.Fast
open Machine (State)
open RootRates (possibilities numeratorAt prior node routed)

open RoundedRates (Prices Trio)

/-- Contract the unrestricted first step before any rounded transition. -/
def initial (u q scale : ℕ) (K : PolicyRow) : State :=
  let w := numeratorAt u q
  let d := u^q*2^500
  let J := possibilities q
  ⟨(J.filter (fun e => routed K 6 (node e) ∧ 0 < w e)).image node,
    fun s => up (w (prior s)) d scale,
    fun j => up (lost (routed K) 6 J node w j) d scale⟩

theorem validInitial (u q scale : ℕ) (K : PolicyRow) :
    (initial u q scale (Machine.gate q K)).valid q := by
  intro s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  have keep := (mem_filter.mp h).2.1
  by_contra bad
  simp [routed,Machine.gate,bad] at keep

theorem first {u q scale : ℕ} (hu : 0 < u) (hq : q ≤ 28) (hi : 0 < scale)
    (K : PolicyRow) :
    let G := Machine.gate q K
    Below q (push u 26 q (lanes shelf (2^500) u) G 6 (seed u q G))
      ((initial u q scale G).read q scale scale) := by
  intro G
  rw [RootRates.submitted u q 26 G hq (by decide)]
  intro f nn
  have pos : 0 < u^q*2^500 := by positivity
  apply add_le_add
  · apply sum_le_sum
    intro s h
    exact mul_le_mul_of_nonneg_right (upTight _ pos hi).1
      (nn (.inl s) (validInitial u q scale K s h))
  apply sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_right (upTight _ pos hi).1 (nn (.inr l) trivial)

def run (V : Prices) (u q scale : ℕ) (K : PolicyRow) : ℕ → State
  | 0 => initial u q scale (Machine.gate q (Limit.limit K))
  | t+1 => Limit.advance 9 (V u (5-t)) (2^500) u q 26 (5-t) scale
      (Machine.gate q (Limit.limit K)) (run V u q scale K t)

theorem valid (V : Prices) (u q scale : ℕ) (K : PolicyRow) (t : ℕ) :
    (run V u q scale K t).valid q := by
  cases t
  · exact validInitial u q scale (Limit.limit K)
  rw [run]
  exact Limit.valid _ _ _ _ _ _ _ _ _ _

def table (V : Prices) (u q scale : ℕ) (K : PolicyRow) (p : ℕ) :=
  if p=7 then seed u q (Machine.gate q (Limit.limit K)) else
  (run V u q scale K (6-p)).read q scale scale

theorem propagate {u q scale : ℕ} (V : Prices) (safe : RoundedRates.Safe V (2^500))
    (K : PolicyRow) (hu : Width u) (hq : q ≤ 28) (hi : 0 < scale)
    (p : ℕ) (h : p < 7) :
    Below q (push u 26 q (lanes shelf (2^500) u) (Machine.gate q (Limit.limit K)) p
      (table V u q scale K (p+1))) (table V u q scale K p) := by
  by_cases z : p=6
  · subst p
    have pos : 0 < u := by rcases hu with rfl|rfl|rfl <;> decide
    exact first pos hq hi (Limit.limit K)
  let t := 5-p
  have a : 6-p=t+1 := by unfold t;omega
  have b : 6-(p+1)=t := by unfold t;omega
  have c : 5-t=p := by unfold t;omega
  unfold table
  rw [if_neg (by omega),if_neg (by omega),a,b,run,c]
  refine Limit.combine shelf (V u p) 26 p 9 (safe u hu p h) (Limit.limit K) _ hu hq hi
     (by positivity) (valid V u q scale K t) ?_
  intro s above
  simp [Machine.gate,Limit.limit,Limit.constrain,show p<6 by omega,show ¬s.base.lit+s.base.one≤9 by omega]

def endpoint (V : Prices) (scale : ℕ) (i : Fin 28) (K : Local) (a : Fin 3) (d : Fin 4) :=
  let u := Event.width a
  let q := i.val+1
  table V u q scale (K a d) 0
    (eval u 26 q d (lanes shelf (2^500) u) (finalLane HistU16B8N1.catalogue (2^500))
      sharedRaw.expand (Machine.gate q (Limit.limit (K a d))) 0)

def receipts {scale : ℕ} (V : Prices) (safe : RoundedRates.Safe V (2^500))
    (i : Fin 28) (K : Local) (hi : 0 < scale) :
    Receipts (2^500) i (Machine.guarded i (fun a d => Limit.limit (K a d))) (endpoint V scale i K) where
  rows := fun a d => table V (Event.width a) (i.val+1) scale (K a d)
  start := fun _ _ _ _ => le_rfl
  steps := by
    intro a d p h
    have hw : Width (Event.width a) := by fin_cases a <;> unfold Width <;> decide
    exact propagate V safe (K a d) hw (by omega) hi p h
  finish := fun _ _ => le_rfl

def trio (V : Prices) (i : Fin 28) (scale : ℕ) (K : Fin 3 → PolicyRow) : Trio :=
  fun a => run V (Event.width a) (i.val+1) scale (K a) 6

theorem joined {V : Prices} (safe : RoundedRates.Safe V (2^500)) (i : Fin 28) (K : Fin 3 → PolicyRow)
    {scale : ℕ} (hi : 0 < scale) (h : 3 ≤ i.val+1) :
    localCharge (2^500) i (Machine.guarded i (fun a _ => Limit.limit (K a))) ≤
      RoundedRates.via (trio V i scale K) i scale (RoundedRates.terminal (i.val+1)) := by
  rw [←RoundedRates.mergeAll]
  refine ((receipts V safe i (fun a _ => K a) hi).bound (by positivity) h).trans ?_
  apply le_of_eq
  apply congrArg (totalPrice i)
  funext a d
  unfold endpoint table
  simp only [RoundedRates.terminalEq]
  rfl

#print axioms joined
