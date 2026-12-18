import Uniform2754ChainWarmProofTraceChainLink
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
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 65536

def curve (D : Books) (u p : ℕ) :=
  if p=5 then (if u=16 then D.a else if u=32 then D.b else D.c) else D.m

def bounds (M : WarmCore.Cube) : WarmCore.Cube := fun l n t => WarmCore.Packet.bound (M l n t) l
def pairs (M : WarmCore.Cube) : WarmCore.Cube := fun l n t => WarmCore.Packet.join (M l n t) l

def trace (D : Books) (u q early late : ℕ) : ℕ → Occupancy
  | 0 => root u q early late
  | n+1 =>
    let i := index (5-n)
    WarmCore.Intake.Flow.trim late
      (rows q (denom u i) (numer u i) (trace D u q early late n) (pairs (curve D u (5-n))))

def checks (D : Books) (u q early late n : ℕ) :=
  let i := index (5-n)
  guards q (denom u i) (numer u i) (trace D u q early late n)
    (bounds (curve D u (5-n)))

theorem record (D : Books) (u q early late : ℕ)
    (hu : Width u) (hq : q ≤ 28)
    (h : ∀ n < 6, checks D u q early late n = true)
    (n : ℕ) (hn : n ≤ 6) :
    let W := trace D u q early late
    let S := Fast.run (quoteTable D) u q (2^192) (choose W) n
    ∀ s ∈ S.retained,S.fineWeight s ≤ weight (W n) s := by
  refine retained u q early late _ _ hq (by rw [trace]) ?_ n hn
  intro t ht p a b
  have e := measured hu (index p)
  let M := curve D u p
  refine ⟨M,bounds M,pairs M,late,?_,e.2.1,e.1,fun _ _ _ _ _ _ => ⟨rfl,rfl⟩,h t ht,?_⟩
  · funext l i f j z
    simp only [quoteTable,if_neg (show p≠6 by unfold p;omega)]
    rfl
  · rw [trace]

#print axioms record
