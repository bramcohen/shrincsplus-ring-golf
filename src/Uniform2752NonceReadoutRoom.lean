import Uniform2752NonceReadoutPhysical

/-! NonceWinnerRoom2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]



private theorem fibreBound {X S Y : Type} [Fintype X] [Fintype S] [Nonempty S]
    (live : X → Prop) (placed : {x // live x} → Y) (supply : X → Y)
    (π : Equiv.Perm (X × S))
    (law : ∀ x : {x // live x}, ∀ s, supply (π (x.val,s)).1 = placed x) (y : Y) :
    Fintype.card {x : {x // live x} // placed x = y} ≤
      Fintype.card {x : X // supply x = y} := by
  let A := {x : {x // live x} // placed x = y}
  let B := {x : X // supply x = y}
  let f : A × S → B × S := fun t =>
    ⟨⟨(π (t.1.val.val,t.2)).1,(law t.1.val t.2).trans t.1.property⟩,
      (π (t.1.val.val,t.2)).2⟩
  have inj : Function.Injective f := by
    intro a b h
    have e : (a.1.val.val,a.2) = (b.1.val.val,b.2) :=
      π.injective (congrArg (fun t : B × S => (t.1.val,t.2)) h)
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst e))) (congrArg Prod.snd e)
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod] at bound
  exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos

#print axioms fibreBound

theorem roomOfReadout
    (u : PoolReadout (installedDraw rows Q sites back) a sites (Replicas rows Q sites)) :
    Room rows Q sites := by
  let G := plan (compiled rows Q) sites
  let n := Q-6
  let X := LocalPool (Rows T a D R) D n
  let live : X → Prop := active (eligible F T a D R)
  letI : Nonempty G.spare := G.hasSpare
  intro i j y
  obtain ⟨e,he⟩ := beforePool rows Q sites back u i j
  let g := G.poolIndex n (Equiv.refl X)
  let flat := G.flatten n
  let π := (flat.symm.trans e).trans (g.symm.trans flat)
  let coin := coinAt T a D R
  let orig := originalAt T a D R installationSeed sites
  let place := fun x : {x // live x} => (coin x.val.1,G.placed i j x)
  let supply := fun x : X => (coin x.1,orig x.1 i j)
  refine fibreBound live place supply π ?_ y
  intro x s
  let w := flat.symm (x.val,s)
  have z : G.flatten n w = (x.val,s) := flat.apply_symm_apply _
  have eq : g (g.symm (e w)) = e w := g.apply_symm_apply _
  have hout : supply (π (x.val,s)).1 =
      (privateTape a D (Replicas rows Q sites) (e w),
       Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.source a D (Replicas rows Q sites) installationSeed sites (key i j) (e w)) := by
    exact congrArg (fun t => (privateTape a D (Replicas rows Q sites) t,
      Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.source a D (Replicas rows Q sites) installationSeed sites (key i j) t)) eq
  rw [hout,← (he w).2,← (he w).1]
  apply Prod.ext
  · exact congrArg (fun t : X × G.spare => coin t.1.1) z
  · change (G.expanded n back).before w i j = G.placed i j x
    rw [G.before_eq,z]
    have h : (G.draw coin back).usable x.val := x.property
    rw [Draw.before,dif_pos h]
    rfl

theorem room_iff_readout :
    Room rows Q sites ↔
      ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
        Nonempty (PoolReadout (installedDraw rows Q sites b) a sites (Replicas rows Q sites)) := by
  refine ⟨poolReadout rows Q sites,?_⟩
  rintro ⟨b,⟨u⟩⟩
  exact roomOfReadout rows Q sites b u

#print axioms roomOfReadout
#print axioms room_iff_readout
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
