import SignLogIssueStages2752
import SignLogRetryEntry2752
import SignLogRetryLower2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.Attached (Layer stage)
open Uniform2752.SignRows (AddressStages Stages)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Issue (Ready treeRun haltRun)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Hash} {v w z : MachineState} {p : Place} {r : Salt} {a : BitVec 256}
    {b b3 b2 b1 b0 : ℕ}

structure Miss (w z : MachineState) (f : Stage) (steps cap : ℕ) : Prop where
  pc : z.pc = failurePC f
  stack : z.getReg .x2 = 0x18d0
  frame : LowerFrame w z
  cost : steps ≤ cap

structure Compare (h : Hash) (v w : MachineState) (l : Layer) (target : ℕ)
    (base chosen : Place) (next : Ready) (cap : ℕ) : Prop where
  pass : Issue.Pass h v w l target base chosen
    (fun t s => next t s ∧ LowerFrame w s) cap
  miss : (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
    Miss w (treeRun h w l).1 (stage l) (treeRun h w l).2.steps cap

theorem Compare.failed {L : Type} (f : L → Place) (j i : L) (l : Layer) (target : ℕ)
    {next : Ready} (d : Compare h v w l target (f j) (f i) next b) :
    let result := evalWithAnswerFn h (AddressStages.selectLeaf
      (fromLeaf (fun x => run v l target (f x)) j l) i)
    result.2.1 ≠ true → Miss w (treeRun h w l).1 (stage l) (treeRun h w l).2.steps b := by
  intro result fail
  apply d.miss
  intro pc
  apply fail
  simp only [result,AddressStages.select_eval,fromLeaf,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,Uniform2752.SignRows.Record.value,decide_eq_true_eq]
  exact pc

theorem Miss.prepend {s : MachineState} {f : Stage} {j k c d : ℕ}
    (m : Miss w z f j c) (fr : LowerFrame s w) (cost : k ≤ d) :
    Miss s z f (k+j) (d+c) :=
  ⟨m.pc,m.stack,fr.trans m.frame,Nat.add_le_add cost m.cost⟩

theorem ends_of_miss {f : Stage} {cap : ℕ}
    (m : Miss w (runPrefix h w f).1 f (runPrefix h w f).2 cap)
    (room : cap + 45 ≤ b) : Ends h w b f :=
  ⟨(Nat.add_le_add m.cost (le_refl 45)).trans room,m.pc,m.frame.retry m.stack,
    fun q hq => m.frame.route q (.inr (.inr (.inl (.inl hq))))⟩

theorem agreement (middle bottom near : Ready)
    (third : Compare h v w .ht2 0 (0,0,0,p.2.2.2) (0,0,p.2.2) middle b3)
    (second : ∀ t s, middle t s → Compare h v s .ht1 t (0,0,p.2.2) (0,p.2) bottom b2)
    (first : ∀ t s, bottom t s → Compare h v s .ht0 t (0,p.2) p near b1)
    (last : ∀ t s, near t s → (evalWithAnswerFn h (owner v r a p t)).2 = none →
      Miss s (haltRun h s).1 .owner (haltRun h s).2.steps b0)
    (limit : b3 + b2 + b1 + b0 + 45 ≤ b) :
    Agreement h w ((program v).S r a) p b := by
  let T := (program v).S r a
  let x := treeRun h w .ht2
  let y := treeRun h x.1 .ht1
  let z := treeRun h y.1 .ht0
  have top (ok : (T.r3 h p).2.1 = true) :
      (middle (T.r3 h p).2.2 x.1 ∧ LowerFrame w x.1) ∧ x.2.steps ≤ b3 :=
    Issue.Pass.transfer (v := v) (h := h) (w := w) (fun c => (0,0,c,p.2.2.2))
      0 p.2.2.1 .ht2 0 third.pass ok
  have mid (h3 : (T.r3 h p).2.1 = true) (h2 : (T.r2 h p).2.1 = true) :
      (bottom (T.r2 h p).2.2 y.1 ∧ LowerFrame w y.1) ∧ x.2.steps + y.2.steps ≤ b3 + b2 := by
    obtain ⟨⟨mx,fx⟩,cx⟩ := top h3
    have ok := Issue.Pass.transfer (v := v) (h := h) (w := x.1) (fun d => (0,d,p.2.2))
      0 p.2.1 .ht1 (T.r3 h p).2.2 (second _ _ mx).pass h2
    exact ⟨⟨ok.1.1,fx.trans ok.1.2⟩,Nat.add_le_add cx ok.2⟩
  constructor
  · intro bad
    exact ends_of_miss (Compare.failed (fun c => (0,0,c,p.2.2.2))
      0 p.2.2.1 .ht2 0 third bad) (by omega)
  · intro h3 bad
    obtain ⟨⟨mx,fx⟩,cx⟩ := top h3
    have miss := Compare.failed (fun d => (0,d,p.2.2)) 0 p.2.1 .ht1
      (T.r3 h p).2.2 (second _ _ mx) bad
    exact ends_of_miss (miss.prepend fx cx) (by omega)
  · intro h3 h2 bad
    obtain ⟨⟨my,fy⟩,cy⟩ := mid h3 h2
    have miss := Compare.failed (fun i => (i,p.2)) 0 p.1 .ht0
      (T.r2 h p).2.2 (first _ _ my) bad
    exact ends_of_miss (miss.prepend fy cy) (by omega)
  · intro h3 h2 h1 bad
    obtain ⟨⟨my,fy⟩,cy⟩ := mid h3 h2
    have ok := Issue.Pass.transfer (v := v) (h := h) (w := y.1) (fun i => (i,p.2))
      0 p.1 .ht0 (T.r2 h p).2.2 (first _ _ my).pass h1
    have miss := last _ z.1 ok.1.1 bad
    exact ends_of_miss (miss.prepend (fy.trans ok.1.2) (Nat.add_le_add cy ok.2)) limit

end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
