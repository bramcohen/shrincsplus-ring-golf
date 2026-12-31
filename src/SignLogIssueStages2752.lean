import SignLogIssue2752

/-! See docs/reduction/SignLogIssueStages2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.SignRows (AddressStages Stages Within)
open Uniform2752.Digest (Place)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

variable {h : Hash} {v w z : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
  {b b3 b2 b1 b0 : ℕ}

theorem trace_subset {α : Type} (x : OracleComp HashSpec α) {qs : List Query}
    (sub : ∀ q ∈ queryTrace h x, q ∈ qs) : Within {q | q ∈ qs} h x := by
  induction x using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change ∀ t ∈ q :: queryTrace h (k (h q)), t ∈ qs at sub
    exact show q ∈ qs ∧ Within {q | q ∈ qs} h (k (h q)) from
      ⟨sub _ (List.mem_cons_self ..),ih (h q) (fun t ht => sub t (List.mem_cons_of_mem _ ht))⟩

abbrev Ready := ℕ → MachineState → Prop

def Pass (h : Hash) (v w : MachineState) (l : Layer) (target : ℕ)
    (base chosen : Place) (next : Ready) (cap : ℕ) : Prop :=
  let rep := run v l target base
  let pick := run v l target chosen
  let actual := treeRun h w l
  (evalWithAnswerFn h rep).1.pc = successPC l →
    (∀ q ∈ queryTrace h pick, q ∈ queryTrace h rep) ∧
    next (readTarget (evalWithAnswerFn h pick).1) actual.1 ∧ actual.2.steps ≤ cap

theorem Pass.transfer {L : Type} (f : L → Place) (j i : L) (l : Layer) (target : ℕ)
    {next : Ready} (d : Pass h v w l target (f j) (f i) next b) :
    let result := evalWithAnswerFn h (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) j l) i)
    result.2.1 = true →
      next result.2.2 (treeRun h w l).1 ∧ (treeRun h w l).2.steps ≤ b := by
  intro result hit
  have pc : (evalWithAnswerFn h (run v l target (f j))).1.pc = successPC l := by
    simp only [result,AddressStages.select_eval,fromLeaf,evalWithAnswerFn_bind,
      evalWithAnswerFn_pure,Uniform2752.SignRows.Record.value,decide_eq_true_eq] at hit
    exact hit
  obtain ⟨cover,ready,limit⟩ := d pc
  have e := leaf_eval (fun x => run v l target (f x)) j i l h (trace_subset _ cover)
  unfold result
  rw [e]
  exact ⟨ready,limit⟩

structure Finish (w z : MachineState) : Prop where
  pc : w.pc = z.pc
  mode : w.getReg .x5 = z.getReg .x5
  code : w.getReg .x10 = z.getReg .x10

theorem Finish.same (e : Finish w z) : SameHalt w z :=
  ⟨by unfold fetch; rw [e.pc], e.mode, e.code⟩

theorem agreement (middle bottom near : Ready)
    (third : Pass h v w .ht2 0 (0,0,0,p.2.2.2) (0,0,p.2.2) middle b3)
    (second : ∀ t s, middle t s → Pass h v s .ht1 t (0,0,p.2.2) (0,p.2) bottom b2)
    (first : ∀ t s, bottom t s → Pass h v s .ht0 t (0,p.2) p near b1)
    (last : ∀ t s, near t s →
      Finish (haltRun h s).1 (haltRun h (ownerStart v r a p t)).1 ∧
        (haltRun h s).2.steps ≤ b0)
    (limit : b3 + b2 + b1 + b0 + 1 ≤ b) : Agreement h w v r a p b := by
  unfold Agreement
  intro T h3 h2 h1
  let x := treeRun h w .ht2
  let y := treeRun h x.1 .ht1
  let z := treeRun h y.1 .ht0
  have e3 : middle (T.r3 h p).2.2 x.1 ∧ x.2.steps ≤ b3 :=
    Pass.transfer (v := v) (h := h) (w := w) (fun c => (0,0,c,p.2.2.2)) 0 p.2.2.1 .ht2 0 third h3
  have e2 : bottom (T.r2 h p).2.2 y.1 ∧ y.2.steps ≤ b2 :=
    Pass.transfer (v := v) (h := h) (w := x.1) (fun d => (0,d,p.2.2)) 0 p.2.1 .ht1 (T.r3 h p).2.2 (second _ _ e3.1) h2
  have e1 : near (T.r1 h p).2.2 z.1 ∧ z.2.steps ≤ b1 :=
    Pass.transfer (v := v) (h := h) (w := y.1) (fun i => (i,p.2)) 0 p.1 .ht0 (T.r2 h p).2.2 (first _ _ e2.1) h1
  obtain ⟨eq,cap⟩ := last _ _ e1.1
  refine ⟨eq.same,?_⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e3.2 e2.2) e1.2) cap) (Nat.le_refl 1)) limit

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
