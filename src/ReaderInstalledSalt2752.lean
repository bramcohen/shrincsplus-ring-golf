import ReaderInstalledRead2752
import Uniform2752CoupledInstall

/-! Decode the genuine tag-two message at the sign entry. ReaderInstalledProducer2752 §9. -/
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
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open Uniform2752.Loop (baseOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg opening)
open CappedWriter (size)

def saltQuery (sk : SecretKey) (m : Message) := SaltWire.seed (tailEntry sk m)

theorem salt_value (sk : SecretKey) (m : Message) :
    (saltQuery sk m).2.toNat =
      2 + sk.toNat % 2^128 * 2^64 + m.toNat * 2^192 := by
  let s := tailEntry sk m
  have load := _root_.Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl
    layout_ok size_lt_limit
  have k0 : s.getMem 0 = sk.extractLsb' 0 64 := load.key 0 (by decide)
  have k1 : s.getMem 8 = sk.extractLsb' 64 64 := load.key 1 (by decide)
  have m0 : s.getMem 48 = m.extractLsb' 0 64 := load.message 0 (by decide)
  have m1 : s.getMem 56 = m.extractLsb' 64 64 := load.message 1 (by decide)
  have m2 : s.getMem 64 = m.extractLsb' 128 64 := load.message 2 (by decide)
  have m3 : s.getMem 72 = m.extractLsb' 192 64 := load.message 3 (by decide)
  have two : (2 : BitVec 64).toNat = 2 := rfl
  refine (block_toNat s 2 (s.getMem 0) (s.getMem 8)).trans ?_
  simp only [k0,k1,m0,m1,m2,m3,two,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have bound := m.isLt
  omega

theorem saltWire (sk : SecretKey) (m : Message) :
    Salt (saltQuery sk m) ∧ Gen sk (saltQuery sk m) ∧ saltPayload (saltQuery sk m) = m := by
  have eq := salt_value sk m
  have bound := m.isLt
  have form : Salt (saltQuery sk m) := ⟨rfl,by omega,by omega⟩
  refine ⟨form,.inl ⟨form,?_⟩,?_⟩
  · unfold candA
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [saltPayload,BitVec.toNat_ofNat]
    omega

def starts (s : Message → BitVec 256) : Starts := fun m => SaltWire.start (s m)

variable {V : Type} {D : Finset Query} {H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V}

def SaltAt (sk : SecretKey) (s : Message → BitVec 256) (G : ReaderGateP size Empty V) :=
  ∀ m, G.T (saltQuery sk m) = s m

theorem starts_eq (s : Message → BitVec 256) (salt : SaltAt sk s G)
    (key_eq : G.sk = sk) (keep : Keeps G D H)
    (cover : ∀ m, saltQuery sk m ∈ D) (m : Message) :
    starts s m = baseOf (tailEntry sk m) H := by
  have g := (saltWire sk m).2.1
  have off : saltQuery sk m ∉ freeP G.fams G.Δ G.sk := by
    rw [key_eq]
    exact fun h => (Finset.mem_filter.mp h).2 g
  exact congrArg SaltWire.start ((keep _ (cover m) off).trans (salt m)).symm

theorem saltFull (O : Ordinary size Empty V) (sk : SecretKey)
    (sites : ∀ b, request (installationSeed sk) b ∈ D)
    (raw : _root_.Alias29.U2754.Images.RawTable)
    (S : Loc → BitVec 256) (s : Message → BitVec 256)
    (z : WordMap (freeP O.families O.Δ sk)) :
    SaltAt sk s (fullGate (O.installedGate D sk sites raw S s) z) := by
  intro m
  obtain ⟨form,g,payload⟩ := saltWire sk m
  have eq := O.installed_salt D sk sites raw S s _ g form
  rw [payload] at eq
  exact (fullGate_genuine (O.installedGate D sk sites raw S s) z g).trans eq

#print axioms salt_value
#print axioms saltWire
#print axioms starts_eq
#print axioms saltFull
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
