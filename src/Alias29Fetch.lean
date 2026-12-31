import Alias29RvPath
import Mathlib.Tactic.Eval
import Alias29Images

namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def window (a o n : Nat) : List (BitVec 32) :=
  List.ofFn fun i : Fin n => BitVec.ofNat 32 (a >>> (32*(o+i.val)))

theorem codeWindow (im : Image) (pc : Word) (a count o n : Nat)
    (hc : im.code = unpack 32 count a) (hp : pc.toNat = 4096 + 4 * o)
    (hn : o+n ≤ count) (hl : 4096 + 4*count < 2^64) :
    CodeAt im pc (window a o n) := by
  have hw : (window a o n).length = n := List.length_ofFn
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hc, show (pc.toNat - 0x1000) / 4 = o by omega, List.prefix_iff_eq_take, hw]
  apply List.ext_getElem
  · rw [hw, List.length_take, List.length_drop, unpack_len]
    omega
  · intro j hj hk
    simp only [List.getElem_take, List.getElem_drop, window, unpack, List.getElem_ofFn]

end Alias29.Images
