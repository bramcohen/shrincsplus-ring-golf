import Uniform2752NonceOverlayCache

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


open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)
open Short2755.Primary.RootGame.FitsCert (P)
open ReturnChoice.Source (EligiblePaid eligiblePaid_iff_of_schedule offerCarryOf offerCarryOf_congr)

variable (t v : Member F T a D R) (i j : Half)
theorem winnerCacheOffMask (raw : v.val.2.1.1 = t.val.2.1.1)
    (seed : (d.row v).seed = (d.row t).seed)
    (one : f.one v = f.one t) (two : f.two v = f.two t)
    (off : ∀ q : ↥D, ¬ (directPlan hb Q sites (winnerOrdered input d f hb Q)).mask i j D t q →
      MemberTab.tab v q = MemberTab.tab t q) :
    let W := winnerOrdered input d f hb Q
    W.cache v = W.cache t ∧ W.quarterExam v = W.quarterExam t := by
  intro W
  let f' := offerInputs input f
  let O := orderedData d f'
  let G := (directPlan hb Q sites O).gate t i j
  have agree (q : Query) (mem : q ∈ D) (n : q ∉ freeP G.fams G.Δ G.sk) :
      ordinaryHash v q = ordinaryHash t q := by
    have e := off ⟨q,mem⟩ (by rw [winnerMask]; exact n)
    simp only [ordinaryHash,extend,dif_pos mem,e]
  obtain ⟨sch,dir⟩ := directOffMask O hb Q sites t i j (ordinaryHash v) agree
  have carry (p : P) : offerCarry v p = offerCarry t p := by
    change offerCarryOf v.val.2.1.1 (ordinaryHash v) p =
      offerCarryOf t.val.2.1.1 (ordinaryHash t) p
    rw [raw]
    exact (offerCarryOf_congr sch dir p).symm
  have start : f'.start v = f'.start t := by
    funext p
    change jointOwnerStartAt input p (offerCarry v p) = jointOwnerStartAt input p (offerCarry t p)
    rw [carry]
  have higher : f'.higher v = f'.higher t := by
    funext p
    apply propext
    change (∃ x : Paid, x.p = p ∧ EligiblePaid v.val.2.1.1 (ordinaryHash v) x) ↔
      (∃ x : Paid, x.p = p ∧ EligiblePaid t.val.2.1.1 (ordinaryHash t) x)
    rw [raw]
    exact exists_congr fun x => and_congr_right fun _ => (eligiblePaid_iff_of_schedule sch dir x).symm
  exact cacheOffMask d f' hb Q sites t v i j seed start higher agree one two

#print axioms winnerCacheOffMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
