import Uniform2754ChainWarmProofTraceChainInitial
import Uniform2754ChainWarmProofTraceChainSlim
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

open WarmCore.Intake (Occupancy)
open Fallback (addN top share)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 65536

def spill (q : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :=
  if q ≤ 9 then 0 else
  addN (fun l => addN (fun h => addN (fun y =>
      if h+y < 26 ∧ j ≤ l+(h+y) then
        w l * Fallback.share (q-l) h y * (if 9 < l+(h+y) then Fallback.top V l (h+y) j else 0)
      else 0)
      (q-l-min (q-l) 2+1)) (min (q-l) 2+1)) (q+1)

theorem spillEq (q : ℕ) (V : Quote) (w : ℕ → ℕ) (j : ℕ) :
    spill q V w j = projected q 26 (Limit.limitedPrice 9 V) w j := by
  unfold spill
  split
  · next h =>
      symm
      unfold projected
      apply sum_eq_zero
      intro l hl
      apply sum_eq_zero
      intro a ha
      apply sum_eq_zero
      intro b hb
      simp only [mem_range] at hl ha hb
      simp [Limit.limitedPrice,show ¬9 < l+(a+b) by omega]
  simp only [projected,Fallback.addEq,Limit.limitedPrice,Fallback.top,Fallback.peakEq,charges,
    Fallback.share,bandWeight,Fallback.chooseEq,together]

def transfer (q : ℕ) (V : Quote) (w : Occupancy) (old : ℕ → ℕ) (k : ℕ) :=
  up (Fallback.projection q 26 V old k) (2^500) 1 +
  up (spill q V (gross (eligible w) q) k) (2^500) 1

def fallback (D : Books) (u q : ℕ) (W : ℕ → Occupancy) : ℕ → ℕ → ℕ
  | 0 => firstFallback q u (W 0)
  | n+1 => fun k =>
    gross (reject (W (n+1)) (panelPrice D u q n (W n))) q k +
    transfer q (Fallback.fromBook (curve D u (5-n))) (W n) (fallback D u q W n) k

def ready (D : Books) (q u : ℕ) (W : ℕ → Occupancy) :=
  (∃ early late,W 0 = root u q early late) ∧
  ∀ n < 6,∃ cut,W (n+1) = clip cut (panelPrice D u q n (W n))

theorem paidRows (D : Books) (u q : ℕ) (W : ℕ → Occupancy) (hw : ready D q u W)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, validPanel D u q n (W n) = true)
    (n : ℕ) (hn : n ≤ 6) :
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ fallback D u q W n k) := by
  induction n with
  | zero =>
    intro S
    obtain ⟨early,late,eq⟩ := hw.1
    exact ⟨firstRun u q early late W _ eq,fun k _ => initialLoss W q u k⟩
  | succ n ih =>
    intro S
    have e := ih (by omega)
    obtain ⟨cut,eq⟩ := hw.2 n (by omega)
    have a := panelStep D q u n cut W hu hq (by omega) (h n (by omega))
      eq _ (Fast.valid _ _ _ _ _ _) e.1 _ e.2
    constructor
    · exact a.1
    intro k _
    simp only [fallback,transfer,Fallback.projEq,spillEq]
    exact a.2 k

theorem allRows (D : Books) (u q early late : ℕ)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, validPanel D u q n (slim D u q early late n) = true)
    (n : ℕ) (hn : n ≤ 6) :
    let W := slim D u q early late
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    (∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s) ∧
    (∀ k ≤ q,S.fallbackWeight k ≤ fallback D u q W n k) := by
  refine paidRows D u q _ ⟨⟨early,late,by rw [slim]⟩,?_⟩ hu hq h n hn
  intro t ht
  exact ⟨late,by rw [slim]⟩

def emptied (D : Books) (u q early late : ℕ) (n : ℕ) : Occupancy :=
  if n < 6 then slim D u q early late n else fun _ _ _ _ _ _ _ => 0

theorem emptyReady (D : Books) (u q early late : ℕ) : ready D q u (emptied D u q early late) := by
  constructor
  · exact ⟨early,late,by simp only [emptied,if_pos (by decide : 0 < 6),slim]⟩
  intro n hn
  by_cases e : n+1 < 6
  · exact ⟨late,by simp only [emptied,if_pos e,if_pos hn,slim]⟩
  refine ⟨2^1024,?_⟩
  funext k i g c F G C
  simp only [emptied,if_neg e,if_pos hn,clip,WarmCore.Intake.Flow.trim,WarmCore.Intake.read,
    WarmCore.Bits.part,if_pos (Nat.mod_lt _ (by positivity : 0<(2:ℕ)^1024)),ite_self]

#print axioms allRows
#print axioms emptyReady
