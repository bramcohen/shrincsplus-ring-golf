import Uniform2754ChainWarmProofTraceChainReject
import Uniform2754ChainWarmProofTraceChainRecord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy Bank)
open Limit (limitedPrice)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65536

def clip (late : ℕ) (R : Bank) : Occupancy := fun k i g c F G C =>
  if k+i>9 then 0 else WarmCore.Intake.Flow.trim late R k i g c F G C

def panelPrice (D : Books) (u q n : ℕ) (w : Occupancy) :=
  let i := index (5-n)
  rows q (denom u i) (numer u i) w (pairs (curve D u (5-n)))

def slim (D : Books) (u q early late : ℕ) : ℕ → Occupancy
  | 0 => root u q early late
  | n+1 => clip late (panelPrice D u q n (slim D u q early late n))

def validPanel (D : Books) (u q n : ℕ) (w : Occupancy) :=
  let i := index (5-n)
  guards q (denom u i) (numer u i) w (bounds (curve D u (5-n)))

def moved (q : ℕ) (V : Quote) (w : Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  up (projected q 26 (charges V) old k) (2^500) 1 +
  up (projected q 26 (limitedPrice 9 V) (gross (eligible w) q) k) (2^500) 1

def due (D : Books) (u q n : ℕ) (W : ℕ → Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  gross (reject (W (n+1)) (panelPrice D u q n (W n))) q k +
    moved q (Fallback.fromBook (curve D u (5-n))) (W n) old k

theorem panelStep (D : Books) (q u n late : ℕ) (W : ℕ → Occupancy)
    (hu : Width u) (hq : q ≤ 28) (hn : n<6)
    (ok : validPanel D u q n (W n) = true)
    (nextW : W (n+1) = clip late (panelPrice D u q n (W n)))
    (S : Machine.State) (hs : S.valid q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s)
    (old : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j) :
    let T := Limit.advance 9 (quoteTable D u (5-n)) (2^500) u q 26 (5-n) (2^192) (gateAt W q) S
    (∀ s ∈ T.retained,T.fineWeight s ≤ weight (W (n+1)) s) ∧
    (∀ k,T.fallbackWeight k ≤ due D u q n W old k) := by
  let p := 5-n
  let M := curve D u p
  let R := panelPrice D u q n (W n)
  have e : quoteTable D u (5-n) = Fallback.fromBook M := by
    funext l i f j z
    simp only [quoteTable,if_neg (show 5-n≠6 by omega)]
    rfl
  have hg := measured hu (index p)
  have hr := chain (k:=26) (d:=2^192) (u:=u) (p:=p) (cut:=0) (by positivity)
    hq hg.2.1 hg.1 S hs (W n) hw old (gross (eligible (W n)) q) ho
    (fun k _ => projectedTotal q (W n) S hs hw k)
    M (bounds M) (pairs M) (gateAt W q) (fun _ _ _ _ _ _ => ⟨rfl,rfl⟩) ok
    (fun _ _ => Nat.zero_le _)
  rw [e]
  intro T
  constructor
  · intro s h
    have h0 := hr.1 s h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hk : gateAt W q p (issue x) = true := (mem_filter.mp hx).2.1
    have pos := chosen (by unfold p;omega : p≤6) hk
    rw [show 6-p=n+1 by unfold p;omega,nextW] at pos
    rw [nextW]
    change _ ≤ weight (clip late R) _
    change 0 < weight (clip late R) _ at pos
    change _ ≤ weight (WarmCore.Intake.Flow.trim 0 R) _ at h0
    simp only [weight,clip,WarmCore.Intake.Flow.trim,Nat.not_lt_zero,if_false] at pos h0 ⊢
    split_ifs at pos ⊢ <;> first | exact h0 | omega
  intro k
  have h := lostBound q p R W (by unfold p;omega) k
  rw [show 6-p=n+1 by unfold p;omega] at h
  unfold due moved
  rw [←add_assoc]
  exact (hr.2 k).trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _)

#print axioms panelStep
