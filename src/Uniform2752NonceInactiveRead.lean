import Uniform2752NonceSupplierBlocks
/-! See NonceCount2752.md. -/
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
open _root_.Alias29.U2752.Coupled (dest_same)
open _root_.Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Uniform2752.Reader.PlaceLayers (cls clsK)
attribute [local irreducible] classifyQuery
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

include a keep in
theorem readFamily (q : Query) (mem : q ∈ D) (k : Fin 4)
    (c : ((d.four S h) k).C) (dec : ((d.four S h) k).decode q = some c)
    (ps : ((d.four S h) k).Presc c) : H q = ((d.four S h) k).word c := by
  have pc : Place (d.four S h) G.Δ G.bg G.sk G.T := by
    rw [← a.families]
    exact G.place
  have gd : GateDisj (d.four S h) G.Δ := by
    rw [← a.families]
    exact gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have gate := gateAt_of_decode (d.four S h) (d.disjoint S h) (k := k) dec
  have off : q ∉ N0 G.Δ (N1 G.fams) := by
    rw [a.families]
    apply not_mem_N0
    · rintro ⟨c,e,_⟩
      rw [(gd q _ gate).1] at e
      cases e
    · rintro ⟨s,e,bad⟩
      rw [gate] at e
      cases e
      exact bad ps
  exact (keep q mem (fun m => off (Finset.mem_filter.mp m).1)).trans (pc.2.1 q _ gate ps)


def ordinaryZeros (S : Loc → BitVec 256) (h : Hash) (p : P) : Zeros p := fun i =>
  let pair := locator (widen (packed p)) (siteIndex p i)
  (U S h pair.1,U S h pair.2)

include a keep hb off in
theorem inactiveQuarter (j : Nonces p) :
    H (ringQuery (packets p (ordinaryZeros S h p) j)) =
      h (ringQuery (packets p (ordinaryZeros S h p) j)) := by
  let r := packets p (ordinaryZeros S h p) j
  let Q := d.Q S h
  have yes : Q.isQ r := valid_packet p _ j
  have dec : Q.decode (ringQuery r) = some r := by
    have ex : ∃ v : Ring, Q.isQ v ∧ (ringQuery r).1 = 0 ∧ v.packet = (ringQuery r).2.toNat :=
      ⟨r,yes,rfl,by simp only [ringQuery,BitVec.toNat_ofNat,Nat.mod_eq_of_lt r.bound]⟩
    have hit : Q.decode (ringQuery r) = some ex.choose := by rw [QData.decode,dif_pos ex]
    have eq := Physical.ring_inj (Q.dec_enc _ _ hit)
    exact hit.trans (congrArg some eq.symm)
  have ps : Q.Presc r := by
    refine ⟨rfl,rfl,?_⟩
    intro z fit active
    have eq : z = p := Physical.position_inj fit.1.symm
    exact (off (eq ▸ active)).elim
  exact readFamily a keep (ringQuery r) (hb (Bank.included rfl)) 0 r dec ps

include a keep hb in
theorem readRecorded (r : Ring) (cell : ringQuery r ∈ (d.R S h).cells)
    (rec : d.recorded (ringQuery r)) : H (ringQuery r) = h (ringQuery r) := by
  let q := ringQuery r
  have dec : ((d.four S h) 2).decode q =
      some (⟨q,cell⟩ : {q // q ∈ (d.R S h).cells}) := by
    change (@dite _ (q ∈ (d.R S h).cells) (Classical.propDecidable _) (fun e => some ⟨q,e⟩)
      (fun _ => none)) = some (⟨q,cell⟩ : {q // q ∈ (d.R S h).cells})
    rw [dif_pos cell]
  exact readFamily a keep q (hb (Bank.included rfl)) 2 ⟨q,cell⟩ dec rec

#print axioms readFamily
#print axioms inactiveQuarter
#print axioms readRecorded

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
