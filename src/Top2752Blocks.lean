import Top2752Retained
import Alias29Sim

/-! Compression costs for the 412 HT3 leaves. Compare the counters
along the same computation, including group refreshes and folded
steps. The scan itself may issue queries of any length. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (calls calls_bind calls_pure hQuery)
open Alias29.Images.FieldTree (Node coefsM seqM)
open ShrincsGolfCandidate.S2795.Scheme
  (compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Machine.Base (compBlocks_map)
set_option autoImplicit false

private theorem step_blocks (h : Hash) (lf c st : ℕ) (ends : List Node) (x : Node) :
    compBlocks h (hQuery (stepQuery lf c st ends x)) =
      calls h (hQuery (stepQuery lf c st ends x)) := by
  unfold stepQuery
  split <;> rfl

private theorem chain_blocks (h : Hash) (lf c : ℕ) (ends : List Node) :
    ∀ (n st : ℕ) (x : Node), compBlocks h (chain lf c ends st n x) =
      calls h (chain lf c ends st n x)
  | 0, _, _ => rfl
  | n+1, st, x => by
    simp only [chain, compBlocks_bind, compBlocks_pure, step_blocks,
      chain_blocks h lf c ends n, calls_bind, calls_pure]

private theorem chains_blocks (h : Hash) (lf : ℕ) (co : List ℕ) :
    ∀ (k c : ℕ) (ends : List Node), compBlocks h (chains lf co k c ends) =
      calls h (chains lf co k c ends)
  | 0, _, _ => rfl
  | k+1, c, ends => by
    simp only [chains, compBlocks_bind, compBlocks_pure, chain_blocks,
      chains_blocks h lf co k, calls_bind, calls_pure]

private theorem seq_blocks {α : Type} (h : Hash) (f : ℕ → OracleComp HashSpec α)
    (one : ∀ i, compBlocks h (f i) = calls h (f i)) :
    ∀ n i, compBlocks h (seqM f n i) = calls h (seqM f n i)
  | 0, _ => rfl
  | n+1, i => by
    simp only [seqM, compBlocks_bind, compBlocks_pure, one,
      seq_blocks h f one n, calls_bind, calls_pure]

private theorem refresh_blocks (h : Hash) (sk : SecretKey) (i : ℕ) (co : List ℕ) :
    compBlocks h (refresh sk i co) = calls h (refresh sk i co) := by
  unfold refresh
  split
  · simp only [coefsM, compBlocks_bind, compBlocks_pure, calls_bind, calls_pure]
    rw [seq_blocks h _ (fun _ => rfl)]
  · rfl

private theorem walk_blocks (h : Hash) (sk : SecretKey) :
    ∀ k i co, compBlocks h (walk sk k i co) = calls h (walk sk k i co)
  | 0, _, _ => rfl
  | k+1, i, co => by
    simp only [walk, compBlocks_bind, compBlocks_pure, refresh_blocks,
      leafMarks, chains_blocks, walk_blocks h sk k, calls_bind, calls_pure]

/-- 447 coefficient blocks and 412 × 923 chain blocks, before any
of the terminal triples are hashed. -/
theorem leaves_blocks (h : Hash) (sk : SecretKey) :
    compBlocks h (leaves sk) = 380723 :=
  (walk_blocks h sk 412 0 []).trans (leaves_calls h sk)

/-- Debit only the scan, including its first hash of each tip. -/
def scanBlocks (s : Scan) (sk : SecretKey) (h : Hash) :=
  compBlocks h (s.run (triples (evalWithAnswerFn h (leaves sk))))

theorem root_blocks (s : Scan) (sk : SecretKey) (h : Hash) :
    compBlocks h (root s sk) = 380723 + scanBlocks s sk h := by
  unfold root scanBlocks
  rw [compBlocks_bind, leaves_blocks, compBlocks_map]

theorem cached_blocks (s : Scan) (sk : SecretKey) (h : Hash) :
    compBlocks h (cached s sk) = 380723 + scanBlocks s sk h := by
  rw [← root_blocks, ← erase, compBlocks_map]

#print axioms leaves_blocks
#print axioms root_blocks
#print axioms cached_blocks
end Alias29.U2752.Top
