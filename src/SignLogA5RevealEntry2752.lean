import SignLogA5TreeEntry2752
import SignLogCanonCalls2752

/-! Isolated call to the next tree after a reveal.
See SignLogA5TreeEntry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer treePC resultPC afterReveal)
open Attached.Route (shift)
open Uniform2752.Digest (Place)
open LowerLeaf (seedWords)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {x : Paid} {s t d w u : MachineState} {l : Layer} {y n c : ℕ}
    {p : Place} {h : Hash} {cut : MachineState → Prop}

private theorem emptyAtCut (run : Steps image s n c t) :
    Canon.L image cut h s n = [] := by
  induction run with
  | refl => rfl
  | @step s u t i k d op step tail ih =>
    by_cases halt : cut s
    · exact Canon.stuck_calls (.inl halt) _
    · exact (Canon.ordinary_step (h := h) halt op step k).1.trans ih

theorem ordinaryTrace (path : Prefix image h cut s t n) (run : Steps image s n c t) :
    TracePrefix h cut s t n [] := by
  have eq := congrArg Prod.fst (path 0)
  rw [Nat.zero_add] at eq
  change Canon.E image cut h s n = t at eq
  intro k
  have out := (Canon.calls_split (im := image) (cut := cut) (h := h) n s k).1
  rw [eq,Nat.add_comm n k,emptyAtCut run] at out
  exact out

structure SameCall (h : Hash) (l : Layer) (s m t : MachineState) (n : ℕ) : Prop where
  path : Prefix image h (stop l) m t n
  trace : TracePrefix h (stop l) m t n []
  pc : t.pc = treePC l
  link : t.getReg .x1 = resultPC l
  stack : t.getReg .x2 = 0x18d0
  tree : s.getReg .x11 = t.getReg .x11
  seed : seedWords s = seedWords t
  pad : t.getMem 0x18f8 = 0

private theorem advanceCall (h : Hash) {m : MachineState} {prev : Layer}
    (pc : m.pc = afterReveal prev) (sp : m.getReg .x2 = 0x18d0)
    (next : (prev = .ht2 ∧ l = .ht1) ∨ (prev = .ht1 ∧ l = .ht0))
    (tree : s.getReg .x11 = m.getMem 4320 >>> shift l)
    (seed : seedWords s = seedWords m) :
    ∃ t, SameCall h l s m t 4 ∧ ∀ q, q ≠ 0x18f8 → t.getMem q = m.getMem q := by
  obtain ⟨t,steps,call,stack,keep⟩ := Attached.advance pc sp
  have cost : Attached.advanceCost prev = 4 := by
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rw [cost] at steps
  have here : Direct.inside revealWindows m.pc := by rw [pc]; cases prev <;> decide
  have go : ¬ stop l m := by
    rw [stop,pc]
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have preRun : Prefix image h (stop l) m t 4 :=
    PathWindow.reveal_prefix (fun _ hi => PathWindow.avoid hi l) here go steps
  have toTree : Attached.TreeCall l (shift l) m t := by
    rcases next with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact call
  obtain ⟨atPc,link,index,pad⟩ := toTree
  refine ⟨t,⟨preRun,ordinaryTrace preRun (Direct.transport reveal_valid here steps),
    atPc,link,stack,tree.trans index.symm,?_,pad⟩,keep⟩
  rw [seed,seedWords,seedWords,keep 24 (by decide),keep 16 (by decide)]

theorem Entry.revealCall (entry : Entry x d w l y u s) (h : Hash) (lower : l ≠ .ht2)
    (which : p = baseAt x.p l ∨ p = chosenAt x.p l) :
    ∃ t, SameCall h l s (start x.v p y l) t 4 ∧
      ∀ q, q ≠ 0x18f8 → t.getMem q = (start x.v p y l).getMem q := by
  have low (q : Word) (hq : q.toNat < 0x18f0) :
      (start x.v p y l).getMem q =
        (decode (pay x.v 0 (BitVec.ofNat 256 p.1.val) p)).getMem q := by
    cases l
    · rfl
    · exact install_low _ _ _ _ _ hq
    · exact install_low _ _ _ _ _ hq
  have tree : s.getReg .x11 = (start x.v p y l).getMem 4320 >>> shift l := by
    rw [low 4320 (by decide)]
    exact entry.treeWord which
  have seed : seedWords s = seedWords (start x.v p y l) := by
    rw [entry.seed p,seedWords,seedWords,low 24 (by decide),low 16 (by decide)]
  cases l with
  | ht2 => exact (lower rfl).elim
  | ht1 => exact advanceCall h (prev := .ht2) rfl rfl (.inl ⟨rfl,rfl⟩) tree seed
  | ht0 => exact advanceCall h (prev := .ht1) rfl rfl (.inr ⟨rfl,rfl⟩) tree seed

theorem SameCall.build {m : MachineState} (call : SameCall h l s m t n)
    (entry : Entry x d w l y u s) (a : Uniform2752.Reuse.Mask.Addr) :
    ∃ b z qs I, Builder h l s b qs ∧ Builder h l t z qs ∧
      (∀ q ∈ qs, permitted a q) ∧ Shared l I b ∧ Shared l I z ∧
      ∃ i, Prefix image h (stop l) m z (n+(4+i)) ∧
        TracePrefix h (stop l) m z (n+(4+i)) qs ∧ i ≤ leafSteps l := by
  obtain ⟨b,z,qs,I,left,right,allowed,lhs,rhs⟩ := builders a h entry.req.pc call.pc
    entry.req.base call.stack entry.req.link call.link call.tree call.seed
  obtain ⟨i,path,tr,lim⟩ := right.path
  exact ⟨b,z,qs,I,left,right,allowed,lhs,rhs,i,call.path.trans path,call.trace.trans tr,lim⟩

#print axioms advanceCall
#print axioms ordinaryTrace
#print axioms Entry.revealCall
#print axioms SameCall.build
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
