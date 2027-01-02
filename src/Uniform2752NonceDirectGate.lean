import ReaderInstalledRoot2752
import Uniform2752NonceInactiveRead
import ReaderGateDisj2752
import SignLogA5Offers2752

/-! Read prescribed non-chain offers and tree cells on the actual installed table. See NonceCount2752.md. -/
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

open _root_.Alias29.Contest.SaltWire (Salt)
open ReaderService (TicketRow)
open TicketRow (Key Table)

open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open Uniform2752.Reader.PlaceLayers (cls clsK)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets (w0 w1 classify_of offer_class)
attribute [local irreducible] classifyQuery
namespace DirectGate
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query} {q : Query}

def Direct (q : Query) := q.1 = 0 ∧ (q.2.toNat % 256 = 4 ∨ q.2.toNat % 256 = 0) ∧ cls q = none

def Fixed (d : Menu V) := ∀ q, Direct q → d.recorded q ∧ d.fixed q

theorem offer (one : q.1 = 0) (tag : w0 q % 256 = 4) : Direct q := by
  refine ⟨one,.inl ?_,?_⟩
  · unfold w0 at tag
    rw [Physical.word_zero] at tag
    omega
  · unfold cls
    rw [classify_of one (by omega),offer_class _ _ tag]
    rfl

theorem read (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (fixed : Fixed d) (direct : Direct q) : H q = h q := by
  have mem : q ∈ D := hb (Bank.included direct.1)
  obtain ⟨recQ,fixQ⟩ := fixed q direct
  by_cases hr : q ∈ (d.R S h).cells
  · have dec : ((d.four S h) 2).decode q =
        some (⟨q,hr⟩ : {q // q ∈ (d.R S h).cells}) := by
      change (@dite _ (q ∈ (d.R S h).cells) (Classical.propDecidable _) (fun e => some ⟨q,e⟩)
        (fun _ => none)) = some (⟨q,hr⟩ : {q // q ∈ (d.R S h).cells})
      rw [dif_pos hr]
    exact readFamily a keep q mem 2 ⟨q,hr⟩ dec recQ
  by_cases hu : q ∈ (d.upper h).cells
  · refine upperRead a keep q mem hu ?_
    have nc : ¬ (d.upper h).chain q := by
      change ¬ (cls q).isSome = true
      rw [direct.2.2]
      decide
    unfold UData.Presc
    rw [if_neg nc]
    exact fixQ
  have tag := direct.2.1
  have sh : Shape q := .inr (.inl (by omega))
  obtain ⟨dn,nf⟩ := shape_disj G.Δ sh
  have gate : gateAt (d.four S h) q = none :=
    gate_none_low (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
      (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) (by omega) hr hu
  have off : q ∉ N0 G.Δ (N1 G.fams) := by
    rw [a.families]
    apply not_mem_N0
    · rintro ⟨c,e,_⟩
      rw [dn] at e
      cases e
    · rintro ⟨s,e,_⟩
      rw [gate] at e
      cases e
  have pc : Place (d.four S h) G.Δ G.bg G.sk G.T := by
    rw [← a.families]
    exact G.place
  have eq := pc.2.2 q dn gate (not_gen_of_form nf)
  rw [← G.hb,a.layer] at eq
  exact (keep q mem (fun u => off (Finset.mem_filter.mp u).1)).trans eq

/-- Extend the candidate table to a completion before comparing direct reads. -/
theorem read_of_agrees_off_free (a : Attached d S h sk G)
    (hb : Bank.book ⊆ D) (fixed : Fixed d) (g : Hash)
    (agree : ∀ x ∈ D, x ∉ freeP G.fams G.Δ G.sk → g x = h x)
    (direct : Direct q) : g q = h q := by
  let H' : Hash := fun x => if x ∈ freeP G.fams G.Δ G.sk then g x else G.T x
  have keep : Keeps G D H' := by
    intro x _ hx
    exact if_neg hx
  by_cases free : q ∈ freeP G.fams G.Δ G.sk
  · exact (if_pos free).symm.trans (read a keep hb fixed direct)
  · exact agree q (hb (Bank.included direct.1)) free

#print axioms offer
#print axioms read
#print axioms read_of_agrees_off_free
end DirectGate

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
