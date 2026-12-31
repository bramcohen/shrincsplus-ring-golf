import ReaderInstalledSource2752
import ReaderGateDisj2752

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.PM
open Channel Channel.Live
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V}

theorem Attached.upper_cell (a : Attached d S h sk G) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = h q) ∧
    ∀ es v, G.Δ.other es q v = (d.upper h).ans es q := by
  have tw : TableWord G.fams G.T := G.place.2.1
  rw [a.families] at tw
  have dec : ((d.four S h) 3).decode q =
      some (⟨q,hq⟩ : {q // q ∈ (d.upper h).cells}) := by
    change (@dite _ (q ∈ (d.upper h).cells) (Classical.propDecidable _) (fun e => some ⟨q,e⟩)
      (fun _ => none)) = some (⟨q,hq⟩ : {q // q ∈ (d.upper h).cells})
    rw [dif_pos hq]
  have gate := gateAt_of_decode (d.four S h) (d.disjoint S h) (k := 3) dec
  refine ⟨fun ps => tw q _ gate ps, ?_⟩
  intro es v
  rw [G.ho]
  change gateOther G.fams G.bg es q v = _
  rw [a.families, gateOther, gate]

theorem Attached.upper_pair {sk' : SecretKey}
    {H : ReaderGateP CappedWriter.size Empty V}
    (a : Attached d S h sk G) (b : Attached d S h sk' H) (q : Query)
    (hq : q ∈ (d.upper h).cells) :
    ((d.upper h).Presc q → G.T q = H.T q) ∧
    ∀ es v w, G.Δ.other es q v = H.Δ.other es q w := by
  have l := a.upper_cell q hq
  have r := b.upper_cell q hq
  exact ⟨fun ps => (l.1 ps).trans (r.1 ps).symm,
    fun es v w => (l.2 es v).trans (r.2 es w).symm⟩

#print axioms Attached.upper_cell
#print axioms Attached.upper_pair
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
