import VerifierPathLink

/-! Concrete costs from tree entry through the next draw or HALT,
including the first parent which precedes the repeating reader. -/
namespace Alias29.U2752.Verifier.PathBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def treeOrdinary (k l : Fin 4) := setupCost k l + 48 + ordinary k l.succ
def treeBlocks (k l : Fin 4) := 1 + blocks k l.succ

variable {s : MachineState} {k : Fin 4} {sig : Wire.Sig2752 k}

theorem Tree.next_draw (l : Fin 3) (h : Tree s sig l.castSucc) :
    Segment image (fun t => ∃ v, Draw sig l.succ v t) s
      (treeBlocks k l.castSucc) (treeOrdinary k l.castSucc) := by
  refine h.enter.bind (b' := blocks k l.succ.castSucc) (o' := ordinary k l.succ.castSucc) ?_
  intro v r
  have tail := layer_bound l r.ready r.pc r.layer r.control
  exact tail.bind (b' := 0) (o' := 0) (fun _ d => .next ⟨v,d⟩)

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

/-- Ordinary costs and HASH blocks of the five disjoint path segments.
The owner starts at its first repeating reader. The other four start
at tree entry with the separately decoded leaf pair. -/
def totalOrdinary (k : Fin 4) := ordinary k 0 + ((List.finRange 4).map (treeOrdinary k)).sum
def totalBlocks (k : Fin 4) := blocks k 0 + ((List.finRange 4).map (treeBlocks k)).sum

theorem profile_costs : ∀ k : Fin 4,
    let a := (col k).val
    let b := (row k).val
    (List.finRange 4).map (treeOrdinary k) = [676,883-70*a,743,838-70*b] ∧
    (List.finRange 4).map (treeBlocks k) = [8,9-a,8,11-b] ∧
    totalOrdinary k = 3395 + 3*(a+b) ∧ totalBlocks k = 39 ∧
    totalOrdinary k + ORACLE_QUERY_RISCV_CYCLES * totalBlocks k =
      [8465,8468,8468,8471].getD k.val 0 := by decide +kernel

end Alias29.U2752.Verifier.PathBudget
