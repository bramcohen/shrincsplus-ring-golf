import SignLogA5GroupTrace2752
import HT3CoeffWalk

namespace Alias29.U2752.Signer.HT3Marks.Ordered
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

section
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Group (CallTrace)
theorem simCalls {α : Type} {R : Execution → α → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec α}
    (sim : ExecSim R exec ideal) (h : Hash) : calls h exec = calls h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: calls h (f (h q)) = q :: calls h (g (h q))
    rw [ih (h q)]

theorem exactCalls {α : Type} {im : Image} {s : MachineState}
    {ideal : OracleComp HashSpec α} {cost : ExecCost}
    (run : SimRun im s ideal cost.steps (fun _ _ k => k = cost)) (h : Hash) :
    calls h (Riscv.execute im cost.steps s) = calls h ideal := by
  have cut : ExecSim (fun _ _ _ _ => True) (Riscv.execute im cost.steps s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run cost.steps le_rfl pure
    rintro t a k ⟨rfl,_⟩ _
    rw [Nat.sub_self,Riscv.execute]
    exact .pure trivial
  exact simCalls cut h

variable {s u t : MachineState} {g : Nat} {h : Hash} {sk : SecretKey}

theorem prfTrace (q : LeafAll.Part .sign h (seed128 sk) g s u t) :
    CallTrace .sign h s u (TreeLeaf.groupCost g).steps
      (calls h (coefsM (seed128 sk) 3 0 g)) := by
  have run := TreeLeaf.run_group (LeafAll.prf_at .sign) q.ready q.bound q.key
  have eq := exactCalls (cost := TreeLeaf.groupCost g)
    (run.conseq le_rfl (fun _ _ _ r _ => r.2.2)) h
  have tr := CallTrace.of_run q.prf
  rw [eq] at tr
  rw [coefsM,calls_bind,calls_pure,List.append_nil]
  exact tr

theorem partTrace (q : LeafAll.Part .sign h (seed128 sk) g s u t) :
    CallTrace .sign h s t (LeafAll.partSteps .sign g)
      (calls h (coefsM (seed128 sk) 3 0 g) ++
        leafCalls h (12*g) (LeafMark.size g) (HT3Coeff.coefs h sk g)) :=
  (prfTrace q).trans (afterPrf q)
end

section
open HT3.Launch.Group (CallTrace)
open HT3Coeff (coefs)
set_option Elab.async false

variable {s t : MachineState} {g i k : Nat} {h : Hash} {sk : SecretKey}

private theorem queryStep {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (q : α → OracleComp HashSpec β) (r : α → OracleComp HashSpec (List β)) :
    calls h (do
      let a ← p
      let x ← q a
      let xs ← r a
      pure (x :: xs)) =
    calls h p ++ (calls h (q (evalWithAnswerFn h p)) ++ calls h (r (evalWithAnswerFn h p))) := by
  simp only [calls_bind,calls_pure,List.append_nil]


private theorem walkStep (sk : SecretKey) (h : Hash) (n i : Nat) (co : List Nat) :
    calls h (Top.walk sk (n+1) i co) =
    calls h (Top.refresh sk i co) ++
      (calls h (Top.leafMarks i (evalWithAnswerFn h (Top.refresh sk i co))) ++
       calls h (Top.walk sk n (i+1) (evalWithAnswerFn h (Top.refresh sk i co)))) := by
  rw [Top.walk]
  exact queryStep h (Top.refresh sk i co) (Top.leafMarks i) (Top.walk sk n (i+1))


theorem noRefresh (sk : SecretKey) (h : Hash) (n : Nat) (co : List Nat)
    (start : 0 < k → i % 12 ≠ 0) (room : i % 12 + k ≤ 12) :
    calls h (Top.walk sk (k+n) i co) =
      leafCalls h i k co ++ calls h (Top.walk sk n (i+k) co) := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add,Nat.add_zero,leafCalls,List.nil_append]
  | succ k ih =>
    have tail := ih (i := i+1) (by omega) (by omega)
    rw [Nat.succ_add,walkStep,Top.refresh,if_neg (start (by omega)),leafCalls]
    rw [calls_pure,evalWithAnswerFn_pure,List.nil_append]
    rw [tail,List.append_assoc,show i+1+k = i+(k+1) by omega]


theorem walkPart (sk : SecretKey) (h : Hash) (n : Nat) (co : List Nat) (hg : g < 35) :
    calls h (Top.walk sk (LeafMark.size g+n) (12*g) co) =
      (calls h (coefsM (seed128 sk) 3 0 g) ++ leafCalls h (12*g) (LeafMark.size g) (coefs h sk g)) ++
        calls h (Top.walk sk n (12*g + LeafMark.size g) (coefs h sk g)) := by
  let k := LeafMark.size g - 1
  have size : LeafMark.size g = k+1 := by unfold k LeafMark.size; omega
  have tail := noRefresh (i := 12*g+1) (k := k) sk h n (coefs h sk g)
    (by omega) (by unfold k LeafMark.size; omega)
  have eq : evalWithAnswerFn h (coefsM (seed128 sk) 3 0 g) = coefs h sk g :=
    HT3Coeff.ideal h (seed128 sk) g
  rw [size,Nat.succ_add,walkStep,Top.refresh,if_pos (show 12*g % 12 = 0 by omega),
    show 12*g / 12 = g by omega,leafCalls]
  rw [eq]
  rw [tail,show 12*g+1+k = 12*g+(k+1) by omega]
  simp only [List.append_assoc]


theorem groupsTrace (a : LeafAll.Groups .sign h (seed128 sk) g s t) (co : List Nat) :
    CallTrace .sign h s t (LeafMark.Fold.total (LeafAll.partSteps .sign) g (35-g))
      (calls h (Top.walk sk (412-12*g) (12*g) co)) := by
  induction a generalizing co with
  | last q =>
    rw [show 412-12*34 = LeafMark.size 34 + 0 by decide,walkPart sk h 0 co q.bound]
    rw [Top.walk,calls_pure h ([] : List Top.Leaf),List.append_nil]
    exact partTrace (sk := sk) q
  | @next g s u v t hg q rest ih =>
    have rem : 412-12*g = LeafMark.size g + (412-12*(g+1)) := by
      rw [LeafMark.full_size hg]; omega
    rw [rem,walkPart sk h _ co q.bound,
      show 12*g + LeafMark.size g = 12*(g+1) by rw [LeafMark.full_size hg]; omega,
      show 35-g = (35-(g+1))+1 by omega,LeafMark.Fold.total.eq_2]
    exact (partTrace (sk := sk) q).trans (ih (coefs h sk g))


theorem builderCalls (q : LeafAll.Returned .sign h (seed128 sk) s t) :
    CallTrace .sign h s t (LeafAll.treeSteps .sign) (calls h (Top.leaves sk)) := by
  obtain ⟨u,setup,groups⟩ := q.trace
  rw [← (LeafAll.tree_prices .sign).1]
  have run := (CallTrace.steps (m := .sign) (h := h) setup).trans
    (groupsTrace (sk := sk) groups [])
  rw [List.nil_append] at run
  exact run
end

#print axioms builderCalls
end Alias29.U2752.Signer.HT3Marks.Ordered
