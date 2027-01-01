import ReaderMeasureFootStable2752
import ReaderMeasureChainFree2752
import Uniform2754ImagesFill

/-! The frozen pre-column record and its indexed coefficient table.
See ReaderMeasureSpace2752, The physical producer. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Alias29.Images.Tree (seed128)
open Uniform2752.Reader.PlaceLayers
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 550
attribute [local irreducible] allTrees total unpackCoefficients Bank.book

structure Snapshot (D : Finset Query) (coin : Draw) where
  raw : RawTable
  privateCoin : coin.I
  retained : D → Option Ans

variable {D : Finset Query} {coin : Draw} (a : Policy D)

def Policy.guard : Policy D :=
  {a with extra := fun d => a.extra d ∨ ∃ k, k < total ∧ (allSched 0).d0 k = d.val}

def Policy.snapshot (i : (base D coin).I) : Snapshot D coin :=
  ⟨i.1.1,i.2.1,a.guard.freeze i.2.2⟩

theorem Policy.record_eq (i : (base D coin).I) (y : D → Ans)
    (keep : ∀ d, a.guard.foot i.2.2 d → i.2.2 d = y d) :
    a.snapshot (coin := coin) i =
      a.snapshot (coin := coin) ⟨i.1,i.2.1,y⟩ :=
  congrArg (Snapshot.mk (D := D) (coin := coin) i.1.1 i.2.1) (a.guard.freeze_eq i.2.2 y keep)

namespace Snapshot
variable (u : Snapshot D coin) (hb : Bank.book ⊆ D)

include hb in
theorem cover (sk : SecretKey) (i : Address) : request (seed128 sk) i ∈ D :=
  hb (Bank.included (q := request (seed128 sk) i) rfl)

def installed (sk : SecretKey) (z : D → Ans) : Query → Ans :=
  Proposal.input (D := D) (install (seed128 sk) D (cover hb sk) u.raw z)

theorem gather_at (sk : SecretKey) (z : D → Ans) :
    gather (fun i => u.installed hb sk z (request (seed128 sk) i)) = u.raw := by
  apply Eq.trans _ (read_installed (seed128 sk) D (cover hb sk) u.raw z)
  apply congrArg gather
  funext i
  change u.installed hb sk z (select (seed128 sk) D (cover hb sk) i).val = _
  rw [installed,Proposal.input,Alias29.U2752.Coupled.fillFree,dif_pos
    (select (seed128 sk) D (cover hb sk) i).property] <;> rfl

def reference := u.installed hb 0 (fun d => (u.retained d).getD 0)

def moved : Equiv.Perm (↥D) := Chain.finite 0 (u.reference hb) hb

#print axioms cover
#print axioms gather_at
end Snapshot
#print axioms Policy.record_eq
end
end Uniform2752.Reader.Prep.Measure
