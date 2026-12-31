import VerifierPathLink
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
def treeOrdinary (k l : Fin 4) := setupCost k l + 48 + ordinary k l.succ
def treeBlocks (k l : Fin 4) := 1 + blocks k l.succ
variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k}
theorem Tree.terminal (h : Tree s sig 3)
  {q : Last.Field139} {m : Uniform2752.Digest.Token} {pk : PublicKey}
  (field : Last.wide (s.getMem 12608) (s.getMem 12616) = q.val)
  (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) :
  Segment image (fun _ => False) s (treeBlocks k 3) (treeOrdinary k 3) := by
 refine h.enter.bind (b' := blocks k 4) (o' := ordinary k 4) ?_
 intro v r
 refine top_bound r.ready r.pc (BitVec.eq_of_toNat_eq r.layer) (q := q) (m := m) ?_ ?_
  (key.keep (r.mem 32 (by decide)) (r.mem 40 (by decide)))
 · rw [r.mem 12608 (by decide), r.mem 12616 (by decide), field]
 · rw [r.mem 4384 (by decide), mark]
#print axioms Tree.terminal
end Alias29.U2752.Verifier.PathBudget
