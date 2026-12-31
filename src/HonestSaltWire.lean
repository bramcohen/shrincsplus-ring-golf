import Alias29Query
import HonestRetryBound
import HonestSignCutoff
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Embedding.Basic
namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Wire
set_option maxRecDepth 5000
set_option maxHeartbeats 500000
abbrev Salt := ZMod (2^92)
def block (s : MachineState) (tag lo hi : Word) : Query :=
 mkQuery 1 (by decide) fun
  | 0 => tag
  | 1 => lo
  | 2 => hi
  | 3 => s.getMem 48
  | 4 => s.getMem 56
  | 5 => s.getMem 64
  | 6 => s.getMem 72
  | _ => 0
def seed (s : MachineState) := block s 2 (s.getMem 0) (s.getMem 8)
def message (s : MachineState) (r : Salt) :=
 block s 3 (BitVec.ofNat 64 r.val) (BitVec.ofNat 64 (r.val / 2^64))
def start (a : BitVec 256) : Salt := a.toNat
def stream (s : MachineState) (a : BitVec 256) (i : Word) : Query :=
 let lo := a.extractLsb' 0 64
 let hi := (a.extractLsb' 64 64 <<< (36 : Nat)) >>> (36 : Nat)
 let hi' := hi + if BitVec.ult (lo+i) lo then 1 else 0
 block s 3 (lo+i) ((hi' <<< (36 : Nat)) >>> (36 : Nat))
end Alias29.Contest.SaltWire
