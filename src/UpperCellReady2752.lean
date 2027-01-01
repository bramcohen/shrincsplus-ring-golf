import ReaderInstalledSource2752
import ReaderGateDisj2752

/-! Entry 72 (census 9.2.3.1): upper answers and table words at a prescribed upper cell.
See docs/reduction/AttachedAnswer2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem Ready2752.UpperCell.checked
    {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = h q) ∧
    ∀ es v, G.Δ.other es q v = (d.upper h).ans es q := by
  have dec : (d.four S h 3).decode q = some (⟨q, hq⟩ : (d.four S h 3).C) := by
    change (@dite _ (q ∈ (d.upper h).cells) (Classical.propDecidable _)
      (fun p => some ⟨q, p⟩) (fun _ => none)) = some ⟨q, hq⟩
    exact dif_pos hq
  have sel : gateAt (d.four S h) q = some ⟨3, ⟨q, hq⟩⟩ :=
    gateAt_of_decode (d.four S h) (d.disjoint S h) dec
  have tw : TableWord G.fams G.T := G.place.2.1
  rw [a.families] at tw
  refine ⟨fun hp => tw q ⟨3, ⟨q, hq⟩⟩ sel hp, ?_⟩
  intro es v
  have ho : G.Δ.other = gateOther G.fams G.bg := G.ho
  rw [ho, a.families]
  unfold gateOther
  rw [sel]
  rfl

#print axioms Ready2752.UpperCell.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
