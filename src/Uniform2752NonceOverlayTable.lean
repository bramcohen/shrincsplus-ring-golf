import Uniform2752NonceOverlayObservation

/-! NonceOverlayCache2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)


open Short2755.Primary.RootGame.FitsCert (P)
open Count (Snapshot)
variable (t v : Member F T a D R) (i j : Half)
    (seed : (d.row v).seed = (d.row t).seed)
    (start : f.start v = f.start t) (higher : f.higher v = f.higher t)
    (off : let G := (directPlan hb Q sites (orderedData d f)).gate t i j
           ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → ordinaryHash v q = ordinaryHash t q)

include seed start higher off in
theorem orderedOffMask :
    orderedTable d f v = orderedTable d f t ∧
    (∀ p : P, ordinaryZeros (d.row v).seed (ordinaryHash v) p =
      ordinaryZeros (d.row t).seed (ordinaryHash t) p) ∧
    (∀ (p : P) (r : Snapshot p), orderedTable d f t p = some r →
      ∀ o u k a, r.present o u a →
        ordinaryVector d.row v p o u k a = ordinaryVector d.row t p o u k a) := by
  let S := (d.row t).seed
  let h := ordinaryHash t
  let g := ordinaryHash v
  let rs := orderedRows d f hb
  let m := (compiled rs Q t).menu
  let G := (directPlan hb Q sites (orderedData d f)).gate t i j
  let H : Hash := fun q => if q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk then G.T q else g q
  have keep : Keeps G D H := fun q mem no => if_pos ⟨mem,no⟩
  have att : Attached m S h (key i j) G := attached (prepare (compiled rs Q)) sites t i j
  have pass (q : Query) (eq : H q = h q) : g q = h q := by
    by_cases hit : q ∈ D ∧ q ∉ freeP G.fams G.Δ G.sk
    · exact off q hit.1 hit.2
    · exact (show H q = g q from if_neg hit).symm.trans eq
  have fixed : DirectGate.Fixed m := directFixed (orderedData d f) hb Q t
  have inactive (p : P) (no : ¬ (orderedCache d f t).active p) :=
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passInactive att keep hb (p := p) no pass fixed
      (fun a pos low => Or.inr ⟨p,no,a,pos,low,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · funext p
    change _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros (d.row v).seed g p) g (f.start v p)
      (f.higher v p) = orderedTable d f t p
    rw [seed,start,higher]
    by_cases live : (orderedCache d f t).active p
    · obtain ⟨r,ok⟩ := live.1
      change orderedTable d f t p = some r at ok
      exact (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passActive att keep hb pass fixed (p := p) (b := f.start t p)
        (W := f.higher t p) ok
        (orderedExamined d f hb Q t p live ok)).trans ok.symm
    · obtain ⟨focus,vec⟩ := inactive p live
      change _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros S g p) g _ _ = _
      unfold _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed
      rw [focus,vec] <;> rfl
  · intro p
    rw [seed]
    exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passZeros att keep hb pass p
  · intro p r ok o u k a mem
    change Count.vectorAt p (ordinaryZeros (d.row v).seed g p) g o u k a =
      Count.vectorAt p (ordinaryZeros S h p) h o u k a
    rw [seed]
    by_cases live : (orderedCache d f t).active p
    · exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.passExamined att keep hb pass
        (orderedExamined d f hb Q t p live ok o u a mem) k
    · exact congrFun (congrFun (congrFun (congrFun (inactive p live).2 o) u) k) a

#print axioms orderedOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
