import ReaderInstalledRead2752
import Uniform2752ReaderPhysicalGates

/-! Tag-three messages and their routed grants survive the exchange. ReaderInstalledProducer2752 §6. -/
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
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_msg msg)

theorem msg_low (m : Message) (r : ZMod (2^92)) :
    (msg r m).2.toNat % 256 = 3 := by
  let q := msg r m
  have t : _root_.Alias29.Shortage.qLow q = 3 := by
    by_contra ne
    have e : frame (msg r m) = none := _root_.Alias29.Shortage.Replay.plain ne
    rw [frame_msg] at e
    cases e
  rw [qLow_eq] at t
  have mod : q.2.toNat % 65536 % 256 = q.2.toNat % 256 :=
    Nat.mod_mod_of_dvd _ (by norm_num)
  change q.2.toNat % 256 = 3
  omega

/-- Tag-three queries lie outside the installed gate's free domain. -/
theorem message_off_gate (a : Attached d S h sk G)
    (q : Query) (low : q.2.toNat % 256 = 3) :
    q ∉ N0 G.Δ (N1 G.fams) ∧
      q ∉ (d.R S h).cells ∧ q ∉ (d.upper h).cells := by
  have hr : q ∉ (d.R S h).cells := by
    intro m
    have := Physical.recorded_low (d.Q S h) (d.M h) (d.rawR h) q m
    omega
  have hu : q ∉ (d.upper h).cells := by
    intro m
    have := Physical.upper_low (Physical.actualUpper d.keep) (d.rawUpper h) q m
    omega
  have gate : gateAt (d.four S h) q = none :=
    gate_none_low (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
      (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h) (by omega) hr hu
  have off : q ∉ N0 G.Δ (N1 G.fams) := by
    rw [a.families]
    apply not_mem_N0
    · rintro ⟨c,e,_⟩
      have byte := deep_low c
      rw [(deepAt_some G.Δ e).2.2] at byte
      omega
    · rintro ⟨s,e,_⟩
      rw [gate] at e
      cases e
  exact ⟨off, hr, hu⟩

theorem message_eq (a : Attached d S h sk G) (keep : Keeps G D H)
    (q : Query) (mem : q ∈ D) (low : q.2.toNat % 256 = 3) : H q = h q := by
  obtain ⟨off, hr, hu⟩ := message_off_gate a q low
  have pc : Place (d.four S h) G.Δ G.bg G.sk G.T := by
    rw [← a.families]
    exact G.place
  refine (keep q mem (fun m => off (Finset.mem_filter.mp m).1)).trans ?_
  have eq := low_bg (K := Empty) (d.upper h) (d.R S h) (d.Q S h) (d.release h)
    (d.M h) d.hidden (d.vs h) (d.fi h) (d.vo h) (d.un h) (d.live h)
    G.T G.Δ G.bg G.sk pc (q := q) (.inr low) hr hu
  rw [← G.hb,a.layer] at eq
  exact eq

theorem release_eq (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ r m, msg r m ∈ D) :
    G.zavail = available d.point H d.profile d.cap := by
  have same (es : History CappedWriter.size) :
      tickets d.point h es = tickets d.point H es := by
    funext p
    apply Set.ext
    intro t
    simp only [tickets,Set.mem_setOf_eq,Issued.SplitSalt.ask]
    apply exists_congr
    intro m
    apply exists_congr
    intro sig
    rw [message_eq a keep _ (cover _ m) (msg_low m (Signer.IssueWire.wire.salt sig))]
  rw [a.release]
  funext es l
  unfold Menu.release available
  rw [same es]

#print axioms msg_low
#print axioms message_off_gate
#print axioms message_eq
#print axioms release_eq
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
