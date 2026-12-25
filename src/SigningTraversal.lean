import SignLoopTermination
import IssuedSignatures

/-! §3.7. Charge every answer to a signing HASH, even an answer
inconsistent with a previous call. Only a hash and generated key
compatible with the path so far need a proof about the issued bytes. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

abbrev Cases := Hash → PublicKey → Prop
abbrev Cut := Cases → MachineState → Nat → Nat → Prop
abbrev Success := Hash → PublicKey → MachineState → Prop

def answer (c : Cases) (q : Query) (a : BitVec 256) : Cases :=
  fun h pk => c h pk ∧ h q = a

/-- `cost` is the continuation for arbitrary answers, `cut` a checkpoint
with the remaining allowances and `win` the obligation on a zero-code
HALT. No continuation is needed at a fault or a rejecting ECALL. -/
inductive Traversal (im : Image) (cost : MachineState → Prop) (win : Success) (cut : Cut) :
    Cases → MachineState → Nat → Nat → Prop where
  | next {c u b o} (reached : cut c u b o) : Traversal im cost win cut c u b o
  | outside {c : Cases} {u b o} (empty : ∀ h pk, ¬ c h pk) (paid : Segment im cost u b o) :
      Traversal im cost win cut c u b o
  | halt {c : Cases} {u} (ok : Halt im u) (done : ∀ h pk, c h pk → win h pk u) :
      Traversal im cost win cut c u 0 1
  | miss {c u} (op : fetch im u = none) : Traversal im cost win cut c u 0 0
  | fault {c u i} (op : fetch im u = some i) (ne : i ≠ .base .ECALL)
      (bad : ordinaryStep u i = none) : Traversal im cost win cut c u 0 1
  | stop {c u} (op : fetch im u = some (.base .ECALL))
      (bad : (u.getReg .x5 = 0 && hashArgumentsValid u) = false)
      (reject : u.getReg .x5 = 1#64 → u.getReg .x10 ≠ 0#64) : Traversal im cost win cut c u 0 1
  | steps {c u v b o k d} (run : Steps im u k d v) (tail : Traversal im cost win cut c v b o) :
      Traversal im cost win cut c u b (d + o)
  | hash {c u q b o} (op : QueryAt im q u)
      (tail : ∀ a, Traversal im cost win cut (answer c q a) (writeHash u a) b o) :
      Traversal im cost win cut c u (q.blocks + b) o
  | weaken {c u b o B O} (run : Traversal im cost win cut c u b o)
      (hb : b ≤ B) (ho : o ≤ O) : Traversal im cost win cut c u B O

namespace Traversal
variable {im : Image} {cost final : MachineState → Prop} {win : Success}
  {cut nextCut : Cut} {c : Cases} {u : MachineState} {b o : Nat}

theorem bind (run : Traversal im cost win cut c u b o)
    (tail : ∀ d v B O, cut d v B O → Traversal im cost win nextCut d v B O) :
    Traversal im cost win nextCut c u b o := by
  induction run with
  | next reached => exact tail _ _ _ _ reached
  | outside empty paid => exact .outside empty paid
  | halt ok done => exact .halt ok done
  | miss op => exact .miss op
  | fault op ne bad => exact .fault op ne bad
  | stop op bad reject => exact .stop op bad reject
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

/-- Keep the whole answer tree for the universal cost proof. -/
theorem segment (run : Traversal im cost win cut c u b o)
    (tail : ∀ d v B O, cut d v B O → Segment im cost v B O) :
    Segment im cost u b o := by
  induction run with
  | next reached => exact tail _ _ _ _ reached
  | outside _ paid => exact paid
  | halt ok _ => exact .stop ok.op (by rw [ok.mode]; simp)
  | miss op => exact .miss op
  | fault op ne bad => exact .fault op ne bad
  | stop op bad _ => exact .stop op bad
  | steps run _ ih => exact .steps run ih
  | hash op _ ih =>
    rw [← op.input]
    exact .hash op.op op.mode op.valid ih
  | weaken _ hb ho ih => exact .weaken ih hb ho

/-- Follow one fixed hash. The surviving pair witnesses that no
`outside` branch can be taken, including at repeated queries. -/
theorem path (run : Traversal im cost win cut c u b o) (h : Hash) (pk : PublicKey)
    (tail : ∀ d : Cases, ∀ v B O, d h pk → cut d v B O → Path h im True final v)
    (done : ∀ v, Halt im v → win h pk v → Path h im True final v) :
    c h pk → Path h im True final u := by
  induction run with
  | next reached => exact fun live => tail _ _ _ _ live reached
  | outside empty _ => exact fun live => (empty h pk live).elim
  | halt ok check => exact fun live => done _ ok (check h pk live)
  | miss op => exact fun _ => .miss trivial op
  | fault op ne bad => exact fun _ => .fault trivial op ne bad
  | stop op bad reject => exact fun _ => .stop trivial op bad reject
  | steps run _ ih => exact fun live => .steps run (ih live)
  | hash op _ ih => exact fun live => .hash op (ih _ ⟨live, rfl⟩)
  | weaken _ _ _ ih => exact ih

#print axioms bind
#print axioms segment
#print axioms path
end Traversal
end Alias29.U2752.Signer
