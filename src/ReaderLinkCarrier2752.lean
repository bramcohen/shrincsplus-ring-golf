import ReaderLinkPrepared2752
import SignLogInstalledGridCarrier2752

/-! ReaderLinkCarrier2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2752
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Channel Channel.Live
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

namespace Expanded
variable {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query} {R : Type}
    [Fintype R] (P : Template K V (eligible F T a D R))

abbrev Pool (n : ℕ) := LocalPool (Rows T a D R × P.spare) D n

def regroup (n : ℕ) : P.space n ≃ Pool P n :=
  (P.flatten n).trans {
    toFun := fun x => ((x.1.1,x.2),x.1.2)
    invFun := fun x => ((x.1.1,x.2),x.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def live (w : Pool P N) := eligible F T a D R w.1.1

variable (records : Member F T a D R → Half → Half → Records)

def family (n : ℕ) : Preparation.Family (live P (N := n)) := by
  intro e i j
  have ok : eligible F T a D R e.val.1.1 := by
    obtain ⟨_,h⟩ := e.property
    exact h
  let u : Member F T a D R := ⟨e.val.1.1,ok⟩
  let g := fullGate (P.gate u i j) (swapCells e.val.2 (P.decode i j u e.val.1.2).2).2
  exact ⟨SignerLog.sub.sizes,K,V,g,P.tree u,P.labels u,records u i j,fun _ => g.T⟩

def event (w : P.space N) (i j : Half) :=
  Preparation.event (live P) (family P records N) (regroup P N w) i j

theorem bound (cap : N ≤ 2^127) :
    (∑ w : P.space N, ∑ i, ∑ j, ind (event P records w i j)) ≤
      ((Fintype.card (P.space N) : ℚ) * (2^128 * 2^128)) *
        (6 * (N : ℚ) * floorQ^2) := by
  let L := Preparation.event (live P) (family P records N)
  have eq := (regroup P N).sum_comp (fun x => ∑ i, ∑ j, ind (L x i j))
  rw [Fintype.card_congr (regroup P N)]
  exact le_trans (le_of_eq eq) (Preparation.bound (live P) (family P records N) cap)

variable (back : LocalPool (Rows T a D R) D N → Half → Half → Tables D)

theorem event_iff (w : P.space N) (i j : Half) :
    event P records w i j ↔
    ∃ h : (P.expanded N back).usable w,
      let u := (⟨w,h⟩ : {x // (P.expanded N back).usable x})
      let B := P.expanded N back
      let g := B.gate u i j
      (records (((P.link N).symm u).1) i j).Exception
        (Records.publicRead g (B.tree u) (B.labels u) g.T (B.suffix u)) := by
  constructor
  · rintro ⟨h,_,bad⟩
    exact ⟨h,bad⟩
  · rintro ⟨h,bad⟩
    exact ⟨h,⟨(regroup P N w).2.2,h⟩,bad⟩

theorem oracle_eq (u : {x // (P.expanded N back).usable x}) (i j : Half) :
    let B := P.expanded N back
    let g := B.gate u i j
    B.oracle u i j =
      destS (schema g.Δ) (N0 g.Δ (N1 g.fams)) (B.tree u) (B.labels u) g.sk g.T (B.suffix u) := by
  intro B g
  unfold Draw.oracle gridDestP
  dsimp only [g]
  rw [B.hd u i j, B.hk u i j]

#print axioms bound
#print axioms event_iff
#print axioms oracle_eq
end Expanded
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
