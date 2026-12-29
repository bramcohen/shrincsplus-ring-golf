import SignLogPackAgreement2752

/-! Count the three physical tree paths and the two owner prefixes.
See SignLogAgreement2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {s t u v w : MachineState} {l : Layer} {i j k b : ℕ}

structure TreePath (h : Hash) (l : Layer) (s t : MachineState) (i : ℕ) : Prop where
  path : Prefix image h (stop l) s t i
  pc : t.pc = successPC l

theorem TreePath.result (d : TreePath h l s t i) (small : i ≤ CYCLE_LIMIT) :
    (treeRun h s l).1 = t ∧ (treeRun h s l).2.steps = i := by
  have eq := d.path.finish (Or.inl (Or.inl d.pc)) small
  have state := congrArg Prod.fst eq
  have cost := congrArg Prod.snd eq
  exact ⟨state,cost⟩

theorem three_paths (top : TreePath h .ht2 s t i) (mid : TreePath h .ht1 t u j)
    (low : TreePath h .ht0 u v k) (small : i+j+k ≤ CYCLE_LIMIT) :
    chain h s = ((haltRun h v).1,i+j+k+(haltRun h v).2.steps) := by
  obtain ⟨x,cx⟩ := top.result (by omega)
  obtain ⟨y,cy⟩ := mid.result (by omega)
  obtain ⟨z,cz⟩ := low.result (by omega)
  unfold chain
  dsimp only
  rw [x,y,z,cx,cy,cz]

/-- The left path continues from the original HT0 exit, including its
reveal. The right path begins with the installed target and cursor. -/
def ComparedPaths (h : Hash) (s w : MachineState) (b : ℕ) : Prop :=
  ∃ t u v x y i j k a c n,
    TreePath h .ht2 s t i ∧ TreePath h .ht1 t u j ∧ TreePath h .ht0 u v k ∧
    Prefix image h ownerStop v x a ∧ Prefix image h ownerStop w y c ∧ PairEnd x y n ∧
    c+n ≤ CYCLE_LIMIT ∧ i+j+k+(a+n)+1 ≤ b

theorem ComparedPaths.compare (d : ComparedPaths h s w b) (small : b ≤ CYCLE_LIMIT) :
    SameHalt (chain h s).1 (haltRun h w).1 ∧ (chain h s).2 + 1 ≤ b := by
  obtain ⟨t,u,v,x,y,i,j,k,a,c,n,top,mid,low,left,right,done,room,budget⟩ := d
  obtain ⟨same,steps⟩ := done.compare left right (by omega) room
  rw [three_paths top mid low (by omega)]
  exact ⟨same,by dsimp only; rw [steps]; exact budget⟩

variable {r : Salt} {a : BitVec 256} {p : Place}

def OnSuccess (h : Hash) (s v : MachineState) (r : Salt) (a : BitVec 256)
    (p : Place) (b : ℕ) : Prop :=
  let T := (program v).S r a
  (T.r3 h p).2.1 = true → (T.r2 h p).2.1 = true → (T.r1 h p).2.1 = true →
    ComparedPaths h s (ownerStart v r a p (T.r1 h p).2.2) b

theorem OnSuccess.agreement (d : OnSuccess h s v r a p b) (small : b ≤ CYCLE_LIMIT) :
    Agreement h s v r a p b := by
  unfold OnSuccess
  intro T top mid low
  exact (d top mid low).compare small

#print axioms TreePath.result
#print axioms three_paths
#print axioms ComparedPaths.compare
#print axioms OnSuccess.agreement
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
