import Uniform2752PacketClassifier

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000


open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.Images
open ShrincsGolfCandidate.S2795.Wire

def leafNext (q : Query) (a : BitVec 256) : Query :=
  mkQuery 1 le_rfl fun w =>
    if w = 0 then ((unpackWord q.2 0 <<< (24 : ℕ)) >>> (24 : ℕ)) + 1024#64 + 1024#64
    else if w = 1 then unpackWord q.2 1
    else if w = 2 then a.extractLsb' 0 64
    else if w = 3 then a.extractLsb' 64 64
    else if w = 4 then a.extractLsb' 128 64
    else if w = 5 then a.extractLsb' 192 64
    else 0

def step (q : Query) (a : BitVec 256) : Option Query :=
  match classifyQuery q with
  | .htLeafFirst _ _ _ => some (leafNext q a)
  | .pkMerge => some (Pk.repeatQ 0 a)
  | .pkRepeat0 => some (Pk.repeatQ 1 a)
  | _ => none

def nonceOf (q : Query) := (unpackWord q.2 0).toNat / 2^33 % 128
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
