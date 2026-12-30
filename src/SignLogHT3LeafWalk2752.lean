import SignLogHT3LeafPrf2752
import LeafTreeRun

/-! See SignLogHT3LeafSeek2752, recovering the exact call list. -/
namespace Alias29.U2752.SignerLog.LeafSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {g j n : Nat} {s t : MachineState} {h : Hash} {sk : SecretKey}

theorem rest_calls (sk : SecretKey) (h : Hash) (co : List Nat) (r : Nat)
    (pos : 0 < j) (endAt : j+n ≤ 12) :
    calls h (Top.walk sk (n+r) (12*g+j) co) =
      portion h g co j n ++ calls h (Top.walk sk r (12*g+(j+n)) co) := by
  induction n generalizing j with
  | zero => rw [Nat.zero_add,Nat.add_zero,portion,List.nil_append]
  | succ n ih =>
    have off : (12*g+j) % 12 ≠ 0 := by omega
    rw [Nat.succ_add,Top.walk,Top.refresh,if_neg off]
    simp only [calls_bind,calls_pure,evalWithAnswerFn_pure,List.nil_append,List.append_nil]
    rw [Nat.add_assoc (12*g) j 1,ih (j := j+1) (by omega) (by omega),portion,
      List.append_assoc,show j+1+n=j+(n+1) by omega]

theorem group_walk (sk : SecretKey) (h : Hash) (co : List Nat) (r : Nat)
    (hg : g < 35) :
    calls h (Top.walk sk (LeafMark.size g+r) (12*g) co) =
      batch h (seed128 sk) g ++ calls h (Top.walk sk r (12*g+LeafMark.size g)
        (evalWithAnswerFn h (coefsM (seed128 sk) 3 0 g))) := by
  have pos : 0 < LeafMark.size g := by unfold LeafMark.size; omega
  have bound : LeafMark.size g ≤ 12 := by unfold LeafMark.size; omega
  generalize e : LeafMark.size g = m at pos bound ⊢
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_add,Top.walk,Top.refresh,if_pos (by omega),show 12*g/12 = g by omega]
    simp only [calls_bind,calls_pure,List.append_nil]
    rw [rest_calls (g := g) (j := 1) (n := m) sk h _ r (by decide) (by omega),
      batch,e,portion,Nat.add_zero,show 1+m = m+1 by omega,List.append_assoc,List.append_assoc]

theorem groups_calls (path : LeafAll.Groups .sign h (seed128 sk) g s t)
    (co : List Nat) :
    Part h s t (Fold.total (LeafAll.partSteps .sign) g (35-g))
      (calls h (Top.walk sk (412-12*g) (12*g) co)) := by
  induction path generalizing co with
  | last q =>
    rw [show 412-12*34 = LeafMark.size 34 + 0 by decide,group_walk sk h co 0 (by decide),
      Top.walk,calls_pure,List.append_nil]
    change Part h _ _ (Fold.total (LeafAll.partSteps .sign) 34 1) _
    rw [Fold.total,Fold.total,Nat.add_zero]
    exact batch_calls q
  | @next g s u v t hg q _ ih =>
    have sz : LeafMark.size g = 12 := by unfold LeafMark.size; omega
    rw [show 412-12*g = LeafMark.size g+(412-12*(g+1)) by omega,
      group_walk sk h co _ (by omega),show 12*g+LeafMark.size g = 12*(g+1) by omega,
      show 35-g = 35-(g+1)+1 by omega,Fold.total]
    exact (batch_calls q).trans (ih _)

theorem leaf_trace (r : LeafMark.Runs .sign h s t (LeafAll.treeSteps .sign)
      (LeafAll.treeCycles .sign) 380723)
    (out : LeafAll.Returned .sign h (seed128 sk) s t) :
    actual h s (LeafAll.treeSteps .sign) = calls h (Top.leaves sk) := by
  obtain ⟨u,setup,path⟩ := out.trace
  have part := Part.before (Retained.ordinary setup) (groups_calls (sk := sk) path [])
  rw [show 35-0 = 35 by rfl,(LeafAll.tree_prices .sign).1] at part
  exact exact_leaves r part

#print axioms rest_calls
#print axioms group_walk
#print axioms groups_calls
#print axioms leaf_trace
end Alias29.U2752.SignerLog.LeafSeek
