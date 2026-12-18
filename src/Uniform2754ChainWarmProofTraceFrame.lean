import Uniform2754ChainWarmProofTraceLightBridge
import Uniform2754ChainWarmProofTraceNoRetained
import Uniform2754ChainWarmProofTraceStream
import Uniform2754ChainWarmProofTraceEndTotal
import Uniform2754ChainWarmProofTraceCube16B8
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
open WarmCore.Intake
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

open Bulk.Capped (grid validated)
open Light.Stream (Saved)
open LeanBridge (binding)

def finalState (u q : ℕ) (K : PolicyRow) :=
  Fast.run (quoteTable grid) u q (2^192) K 6

structure Frame (u q : ℕ) where
  policy : PolicyRow
  values : Occupancy
  debt : List ℕ
  positive : ∀ s ∈ (finalState u q policy).retained, 0 < weight values s
  fine : ∀ s ∈ (finalState u q policy).retained, (finalState u q policy).fineWeight s ≤ weight values s
  wild : ∀ k ≤ q,(finalState u q policy).fallbackWeight k ≤ debt.getD k 0

theorem lastGate (V : Prices) (u q scale : ℕ) (W : ℕ → Occupancy)
    (s : Marked) (hs : s ∈ (Fast.run V u q scale (Inverse.choose W) 6).retained) :
    0 < weight (W 6) s := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hs
  have ok : gateAt W q 0 (Forward.issue e) = true := (mem_filter.mp he).2.1
  exact Inverse.chosen (W:=W) (q:=q) (s:=Forward.issue e) (by decide : 0 ≤ 6) ok

def pack (u q e t : ℕ) (hu : Width u) (hq : q ≤ 28)
    (w : Occupancy) (v : ℕ → ℕ) (l : List ℕ)
    (ok : Saved (binding grid u q e t) 6 w v)
    (debits : (List.range (q+1)).map v = l) : Frame u q := by
  have paid := LeanBridge.paid grid u q e t hu hq
    (List.all_eq_true.mpr fun i hi => ok.passed i (List.mem_range.mp hi))
  refine ⟨Inverse.choose (slim grid u q e t),w,l,?_,?_,?_⟩
  · rw [ok.seen,LeanBridge.state _ _ _ _ _ _ hu (by decide)]
    exact lastGate _ _ _ _ _
  · rw [ok.seen]
    exact paid.1
  · intro k hk
    rw [←Inverse.report q v l debits k hk,ok.costs]
    exact paid.2 k hk

def allMarked (q : ℕ) : Finset Marked :=
  (range (q+1)).biUnion fun k =>
    (range (q-k+1)).biUnion fun i =>
      (range (q-k-i+1)).biUnion fun g =>
        (range (q-k-i-g+1)).biUnion fun c =>
          (range (min i 1+1)).biUnion fun F =>
            (range (min g 1+1)).biUnion fun G =>
              (range (min c 1+1)).image fun C => (⟨⟨k,i,g,c⟩,F,G,C⟩ : Marked)

theorem memUniverse (s : Marked) (q : ℕ) : s ∈ allMarked q ↔ Sound s q := by
  rcases s with ⟨⟨k,i,g,c⟩,F,G,C⟩
  simp only [allMarked,mem_biUnion,mem_range,mem_image,Sound,Counts.size,Marked.mk.injEq,Counts.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,d,hd,e,he,f,hf,g,hg,h,hh,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
    omega
  · intro h
    exact ⟨k,by omega,i,by omega,g,by omega,c,by omega,F,by omega,G,by omega,C,by omega,
      ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

#print axioms pack
#print axioms memUniverse

abbrev Frames (i : Fin 28) := (a : Fin 3) → Frame (Event.width a) (i.val+1)

def triple (i : Fin 28) (a : Frame 16 (i.val+1)) (b : Frame 32 (i.val+1))
    (c : Frame 64 (i.val+1)) : Frames i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun x => Fin.elim0 x)))

namespace Frames
open Bulk.Capped (Supply delivered fastWitness endpointCost)
variable {i : Fin 28}
def choose (T : Frames i) := fun a => (T a).policy

def live (T : Frames i) := (allMarked (i.val+1)).filter fun s =>
  ∃ a,0 < weight (T a).values s

def table (T : Frames i) (fee : Row → ℚ) : Supply where
  states := live T
  kept := fun a => weight (T a).values
  wild := fun a k => (T a).debt.getD k 0
  fees := fee

theorem covered (T : Frames i) (fee : Row → ℚ) :
    Bulk.Capped.Covers (delivered i (choose T)) (i.val+1) (table T fee) := by
  constructor
  · intro s hs
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hs
    exact mem_filter.mpr ⟨(memUniverse s _).mpr
      (Fast.valid (quoteTable grid) (Event.width a) (i.val+1) (2^192) (T a).policy 6 s ha),
      a,(T a).positive s ha⟩
  · exact fun a => (T a).fine
  exact fun a => (T a).wild

def rates (i : Fin 28) := Bulk.GridInvoice.bill grid WarmCore.Cube16B8.data i

theorem finish (T : Frames i) (hi : 3 ≤ i.val+1) (fee : Row → ℚ)
    (fine : ∀ s ∈ live T, rates i (.inl s) ≤ fee (.inl s))
    (wild : ∀ k ≤ i.val+1, rates i (.inr k) ≤ fee (.inr k))
    (x : ℚ) (hx : (table T fee).amount i (2^192) ≤ x) :
    Tight.Witness (2^500) i x := by
  have hq : i.val+1 ≤ 28 := by omega
  refine fastWitness i hi (choose T) (table T fee) (covered T fee) ?_ ?_ x hx
  · intro s hs
    have sound := (memUniverse s _).mp (mem_filter.mp (show s ∈ live T from hs)).1
    refine le_trans ?_ (fine s hs)
    exact sum_le_sum fun d _ => Send.finalUpper validated.m WarmCore.Cube16B8.valid hq d sound
  intro k hk
  refine le_trans ?_ (wild k hk)
  exact sum_le_sum fun d _ => Send.looseUpper validated.m WarmCore.Cube16B8.valid hq d hk

#print axioms finish
