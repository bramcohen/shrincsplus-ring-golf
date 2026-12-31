import Uniform2752NonceReturnWinner
import Uniform2752NonceReturnRelation

/-! Identify physical salts and all bounded picks on compatible trials. See NonceCount2752.md. -/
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

namespace ReturnChoice.Source
open _root_.Alias29.Contest.SaltWire (index)
open _root_.Alias29.U2752.LogCap (tailEntry saltAt answer)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open BankHistory (picked Blocked Winner issuedWinner)
variable {V : Type} {D : Finset Query} {s : Source V} {w v : Trial Empty}
  {m : Message} {z : Signature size}

theorem sameSalt (a : s.Fits D w) (b : s.Fits D v) (m : Message) (i : ℕ) :
    saltAt (tailEntry w.sk m) w.h i = saltAt (tailEntry v.sk m) v.h i := by
  obtain ⟨_,_,_,_,cover,_,_,_,attach,salt,keep⟩ := a
  obtain ⟨_,_,_,_,cover',_,_,_,attach',salt',keep'⟩ := b
  have e := (starts_eq s.salt salt attach.key_eq keep cover m).symm.trans
    (starts_eq s.salt salt' attach'.key_eq keep' cover' m)
  unfold saltAt
  rw [e]

theorem queryAt (w : Trial Empty) (m : Message) {i : ℕ} (hi : i < 2^25) :
    msg (saltAt (tailEntry w.sk m) w.h i) m = index (tailEntry w.sk m) w.h i := by
  have loaded : Uniform2752.Loop.Loaded (tailEntry w.sk m) m :=
    (_root_.Alias29.Images.StartupGuard.initial_inputs sub w.sk m rfl rfl
      SignerLog.layout_ok SignerLog.size_lt_limit).message
  have eq := Uniform2752.Loop.nonce_index loaded (by decide : 2^25 ≤ 2^64) w.h
    (2^25 - 1 - i) (by omega)
  rw [show 2^25 - (2^25 - 1 - i + 1) = i by omega] at eq
  exact eq

theorem pickAt (a : s.Fits D w) (m : Message) {i : ℕ} (hi : i < 2^25) :
    picked w m s.pair i = Uniform2752.Digest.pick (mark s.pair)
      (s.hash (msg (saltAt (tailEntry w.sk m) w.h i) m)) := by
  obtain ⟨_,_,_,_,_,messages,_,_,attach,_,keep⟩ := a
  let r := saltAt (tailEntry w.sk m) w.h i
  unfold picked answer
  rw [← queryAt w m hi,message_eq attach keep _ (messages r m) (msg_low m r)]

theorem samePick (a : s.Fits D w) (b : s.Fits D v) (m : Message) {i : ℕ} (hi : i < 2^25) :
    picked w m s.pair i = picked v m s.pair i := by
  rw [pickAt a m hi,pickAt b m hi,sameSalt a b m i]

theorem winnerOf (a : s.Fits D w) (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some z) :
    Winner w m s.pair z :=
  issuedWinner w (by rw [a.1] <;> rfl) (by rw [a.1] <;> rfl) a.2.2.2.1 out

#print axioms sameSalt
#print axioms queryAt
#print axioms pickAt
#print axioms samePick
#print axioms winnerOf
end ReturnChoice.Source

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
