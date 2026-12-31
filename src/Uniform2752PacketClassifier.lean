import Alias29ColumnMessage
import Alias29TreePackets
import Alias29PkQueries
import ChainDigitCode
import FoldRoundCode
import VerificationLeafPacket
namespace Alias29.U2752.PacketClassifier
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery unpackWord query_word)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame msg)
set_option autoImplicit false
inductive PacketKind where
 | framed
 | ringQuarter
 | ringHalf
 | ringUnary
 | prf
 | offer (layer : Nat)
 | pkMerge
 | pkRepeat0
 | pkRepeat1
 | bgsOwnerRoot (idx : Nat)
 | bgsMerkle (height idx : Nat)
 | wotsChain (layer tree leaf digit step : Nat)
 | htLeafFirst (layer tree leaf : Nat)
 | htLeafAgain (layer tree leaf : Nat)
 | htMerkle (layer tree idx height nonce : Nat)
 | other
 deriving DecidableEq, Repr
def classifyWords (w0 w1 : Nat) : PacketKind :=
 let tag := w0 % 256
 let kind := w0 / 256 % 16
 let layer := w0 / 4096 % 16
 if tag = 231 then
  let deg1 := w1 / 2^8 % 64
  let row := w1 / 2^26 % 64
  if deg1 = 8 ∧ row = 1 then .ringQuarter
  else if deg1 = 8 ∧ row = 0 then .ringHalf
  else if 1 ≤ deg1 ∧ deg1 ≤ 7 ∧ row < 2 then .ringUnary
  else .other
 else if tag = 1 then .prf
 else if tag = 4 then .offer (layer % 4)
 else if tag = 0 then
  if w0 = 0x80003200 then .pkMerge
  else if w0 % 2^33 = 0x80003a00 then
   if w0 / 2^33 % 2 = 0 then .pkRepeat0 else .pkRepeat1
  else if kind = 5 then .bgsOwnerRoot (w0 / 65536 % 4096)
  else if kind = 6 then .bgsMerkle (w0 / 2^28 % 32) (w0 / 65536 % 4096)
  else if kind = 0 ∧ layer < 4 then
   .wotsChain layer w1 (w0 / 65536 % 4096) (w0 / 2^28 % 32) (w0 / 2^33 % 128)
  else if kind = 1 ∧ layer < 4 then .htLeafFirst layer w1 (w0 / 65536 % 4096)
  else if kind = 9 ∧ layer < 4 then .htLeafAgain layer w1 (w0 / 65536 % 4096)
  else if kind = 2 ∧ layer < 4 then
   .htMerkle layer w1 (w0 / 65536 % 4096) (w0 / 2^28 % 32) (w0 / 2^33 % 128)
  else .other
 else .other
open scoped Classical in
noncomputable def classifyQuery (q : Query) : PacketKind :=
 if (frame q).isSome then .framed
 else if q.1 ≠ 0 then .other
 else classifyWords (unpackWord q.2 0).toNat (unpackWord q.2 1).toNat
end Alias29.U2752.PacketClassifier
