import Uniform2754IncompletePrefixRateTier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {i : ℕ} {x : Ticket} {y b : Bucket q}

def stopCode (z : Stopped.Term k q i x) := (z.state.r,z.state.inner)

def sampleBox (k : Fin 3) (i : ℕ) (x : Ticket) (y : Bucket q)
    (r : Fin q → ℕ) (a : Fin q) (w : Ticket) :=
  if r a = 0 then Event.owner k w ≠ Event.owner k x else
    (∀ t ≤ r a, (Event.path k w).site t = (Event.path k (y a)).site t) ∧
      ∀ j ≤ i, Event.digits w j = Event.digits (y a) j

theorem rebuildBox (P : Stopped.Plan k i x b)
    (hy : Uniform2754.HighSource.history P.box y) :
    P.box = sampleBox k i x y P.stop := by
  funext a w
  by_cases h : P.stop a = 0
  · simp only [Stopped.Plan.box,sampleBox,if_pos h]
  have atY := hy a
  rw [Stopped.Plan.box,if_neg h] at atY
  rw [Stopped.Plan.box,sampleBox,if_neg h,if_neg h]
  apply propext
  exact ⟨fun u => ⟨fun t ht => (u.1 t ht).trans (atY.1 t ht).symm,
    fun j hj => (u.2 j hj).trans (atY.2 j hj).symm⟩,
    fun u => ⟨fun t ht => (u.1 t ht).trans (atY.1 t ht),
    fun j hj => (u.2 j hj).trans (atY.2 j hj)⟩⟩

theorem termExt {z w : Stopped.Term k q i x} (code : stopCode z = stopCode w)
    (box : z.box = w.box) (u : z.state.U = w.state.U)
    (c : z.state.C = w.state.C) (d : z.state.d = w.state.d) : z = w := by
  rcases z with ⟨z,⟨uz,cz,rz,dz,iz,_,_,_,_,_,_,_,_,_⟩⟩
  rcases w with ⟨w,⟨uw,cw,rw,dw,iw,_,_,_,_,_,_,_,_,_⟩⟩
  simp only [stopCode,Prod.mk.injEq] at code
  dsimp only at box u c d
  obtain ⟨rfl,rfl⟩ := code
  subst w uw cw dw
  rfl

#print axioms rebuildBox
#print axioms termExt
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
