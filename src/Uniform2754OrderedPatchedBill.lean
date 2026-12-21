import Uniform2754OrderedPatchedTarget
import Uniform2754OrderedConditionalBudget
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


open Stopping.Patched

theorem patchedMean (j B : ℕ) (s : Vector11) (z : Core k) (x : Ticket) (F : Ticket → ℚ) :
    avg (fun y : Core k => F (activeTicket k (patchCore (j+1) z y) B s x)) =
      avg (fun r => F (Stopping.Patched.target j B z s x r)) := by
  let : Nonempty (Vector11 × PhysicalRanks.Column × Event.Other k) := ⟨(draw k x).2⟩
  symm
  rw [avgCongr (draw k),avgProd (A:=Core k)]
  simp only [Stopping.Patched.target,Equiv.apply_symm_apply,avgConst]

def stopPrice (j e : ℕ) (F : Ticket → ℚ) (r : Ticket) :=
  ∑ d ∈ range (e+1), F (force j d (len e d) r) / 2^(len e d)

theorem pricedMean (j B e : ℕ) (s : Vector11) (z : Core k) (x : Ticket) (F : Ticket → ℚ)
    (top : j+1+e ≤ 44) :
    avg (fun y : Core k => F (activeTicket k (patchCore (j+1) z y) B s x)) =
      avg (fun r => stopPrice j e F (Stopping.Patched.target j B z s x r)) :=
  (patchedMean j B s z x F).trans (anchored j B s z x e F top).symm

theorem stopped (p : Fin 44) (f : Fin g.length ↪ Fin n)
    (h : 0 < g.length) (i : Fin g.length) (last : i.val = g.length-1)
    (top : p.val+1+(g.get i).1 ≤ 44) :
    residual p B z s A x g f =
      avg (fun r => stopPrice p.val (g.get i).1
        (continuation p B (pinSets p.val z A g f) (f i) (g.get i).1)
        (Stopping.Patched.target p.val B z s.2 x r)) := by
  have id : i = ⟨g.length-1,Nat.sub_lt h (by decide)⟩ := Fin.ext last
  subst i
  rw [residual,dif_pos h]
  exact pricedMean _ _ _ _ _ _ _ top

#print axioms stopped
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
