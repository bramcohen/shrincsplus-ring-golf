import SignLogIssueStages2752
import SignLogHeadTrace2752
import SignLogPathCut2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Lower (depth chosen sibling children)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Descent (l : Lower.Layer) (r : ℕ) (a b : Lower.Pairs) (s t : MachineState) : Prop where
  left : Lower.Trail l r a s
  right : Lower.Trail l r b t
  root : a (depth l r) = b (depth l r)
  link : ∀ j, j < depth l r →
    s.getMem (chosen l r (j+1) a + 16) = t.getMem (chosen l r (j+1) a + 16)
  lo : s.getMem (sibling l r 0 a) = t.getMem (sibling l r 0 a)
  hi : s.getMem (sibling l r 0 a + 8) = t.getMem (sibling l r 0 a + 8)

namespace Descent
variable {l : Lower.Layer} {r k k' : ℕ} {a b : Lower.Pairs}
    {s t u v : MachineState}

theorem pairs (d : Descent l r a b s t) (j : ℕ) (hj : j ≤ depth l r) : a j = b j := by
  suffices aux : ∀ n i : ℕ, i + n = depth l r → a i = b i from
    aux (depth l r - j) j (by omega)
  intro n
  induction n with
  | zero =>
    intro i e
    rw [show i = depth l r by omega]
    exact d.root
  | succ n ih =>
    intro i e
    have lt : i < depth l r := by omega
    have ptr : chosen l r (i+1) a = chosen l r (i+1) b := by
      unfold chosen
      rw [ih (i+1) (by omega)]
    rw [← d.left.next i lt,← d.right.next i lt,← ptr]
    unfold children
    rw [d.link i lt]

theorem label (d : Descent l r a b s t) : Lower.label l r a s = Lower.label l r b t := by
  have ptr : sibling l r 0 a = sibling l r 0 b := by
    unfold sibling
    rw [d.pairs 0 (Nat.zero_le _)]
  unfold Lower.label
  dsimp only
  rw [← ptr,d.lo,d.hi]

theorem target (d : Descent l r a b s t)
    (x : Lower.Output l r k a s u) (y : Lower.Output l r k' b t v) :
    readTarget u = readTarget v := by
  rw [path_target x,path_target y,d.label]

theorem same (x : Lower.Trail l r a s) (y : Lower.Trail l r b t)
    (root : a (depth l r) = b (depth l r))
    (mem : ∀ q, Lower.Cell q → s.getMem q = t.getMem q ∧
      s.getMem (q+8) = t.getMem (q+8) ∧ s.getMem (q+16) = t.getMem (q+16)) :
    Descent l r a b s t :=
  ⟨x,y,root,fun j hj => (mem _ (x.child (j+1) hj)).2.2,
    (mem _ (x.other 0 (Nat.zero_le _))).1,(mem _ (x.other 0 (Nat.zero_le _))).2.1⟩

end Descent
end
noncomputable section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open Alias29.U2752.KeygenPath (selfRunUntil queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer Inputs lower resultPC)
open Uniform2752.Asked (calls calls_bind calls_pure)
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (AddressStages)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {v s t : MachineState} {l : Layer} {qs : List Query}
    {n k r : ℕ} {pairs : Lower.Pairs}

theorem through_result (a : TracePrefix h (stop l) s t n qs)
    (inputs : Inputs l r k pairs t) (pc : t.pc = resultPC l)
    (hit : t.getReg .x10 = 1) (room : n ≤ CYCLE_LIMIT) :
    queryTrace h (selfRunUntil image (stop l) CYCLE_LIMIT s) = qs := by
  obtain ⟨u,j,c,go,_,_,out⟩ := PathWindow.after_dispatch inputs pc hit
  exact a.finish go (.inl out.pc) room

theorem clean_tree {L : Type} (f : L → Place) (base i : L) (target : ℕ)
    (addr : Uniform2752.Reuse.Mask.Addr) (trace : queryTrace h (run v l target (f base)) = qs)
    (ok : ∀ q ∈ qs, permitted addr q) :
    Clean h addr (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) base l) i) := by
  unfold Clean
  rw [leaf_calls,fromLeaf,calls_bind,calls_pure,List.append_nil,record_calls]
  change ∀ q ∈ queryTrace h (run v l target (f base)), permitted addr q
  rw [trace]
  exact ok
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
