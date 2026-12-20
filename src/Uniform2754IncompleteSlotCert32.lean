import Uniform2754IncompleteSlotRoots
import Mathlib.Tactic.Eval
/-!
The certificate of `solve` for the slot roots of group 32 of `combos28` (cuts 32 and 28, load 28,
penalty 15), kernel-checked level by level in chunks (judeallred-f1, CH40b).

`Lv`, `X`, `cl`, `rs` and `C` are computed by `eval%`.  `C` is a certificate: it is used only
through the kernel-checked chunk declarations `t_d_i` (each `decide +kernel` on `chk`), and `t_ok`
is what they prove: every entry of every level represents `solve` on the classes `cl`.
-/
namespace Uniform2754.IncompleteSlotCert32

open IncompleteSlots IncompleteSolveEval IncompleteSolveCert IncompleteSlotRoots

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

def grp : List Weight × ℕ × List ℕ := combos28.getD 32 ([], 0, [])
def cl : List Weight := eval% grp.1
def rs : List ℕ := eval% grp.2.2
def Lv : ℕ := eval% lvOf 15 cl rs
def X : ℕ := eval% xOf 15 Lv cl rs
def pp : Par := ⟨15, Lv, X⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def C : List Tree := eval% gen ⟨15, Lv, X⟩ cl rs

solve_cert t pp (by decide) cl C [(40, 2), (40, 3), (40, 6), (100, 7), (100, 20), (100, 50), (600, 4), (600, 2)]

#print axioms t_ok

end Uniform2754.IncompleteSlotCert32
