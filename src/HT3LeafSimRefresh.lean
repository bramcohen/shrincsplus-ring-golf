import HT3LeafSimBody
import LeafTreeRun

/-! Simulate the exact coefficient refresh of Top.walk. A new group
uses the PRF replies of this branch. Other leaves reuse its digits. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open LeafMark LeafAll Signer.HT3Coeff
open Signer.HT3Marks (Triple)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {sk : SecretKey} {s t u : MachineState} {i g j X : Nat} {co : List Nat}

/-- Memory outside the packet, coefficient scratch and chain endpoints. -/
def Safe (p : Word) : Prop :=
  LeafPoly.OutsideCoeffs p ∧ OutsideLoop .keygen p ∧ p.toNat ≠ 0x2008

structure Prepared (s : MachineState) (i : Nat) (co : List Nat) : Prop where
  entry : LeafAll.Entry .keygen s (i/12) (i%12)
  table : ∃ X, Table s (i/12) X ∧ co = coefsOf (digits (i/12)) X

structure Finished (t : MachineState) : Prop where
  pc : t.pc = t.getReg .x1 &&& ~~~1#64
  dst : t.getReg .x3 = triples 412
  leaf : t.getReg .x4 = 412

/-- At the first leaf of a group only the PRF entry is required.
At the very end the last dispatch has already returned. -/
structure Cursor (sk : SecretKey) (s : MachineState) (i : Nat) (co : List Nat) : Prop where
  key : TreeLeaf.Seed s (seed128 sk)
  fresh : i < 412 → i%12 = 0 → TreeLeaf.Ready (prologue .keygen) s (i/12)
  reuse : i < 412 → i%12 ≠ 0 → Prepared s i co
  done : i = 412 → Finished s

structure Refreshed (sk : SecretKey) (s t : MachineState) (i : Nat) (co : List Nat) : Prop where
  data : Prepared t i co
  key : TreeLeaf.Seed t (seed128 sk)
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ p, Safe p → t.getMem p = s.getMem p

def refreshCost (i : Nat) : ExecCost :=
  if i%12 = 0 then throughCost (i/12) else .zero

theorem coefs_eq (seed : BitVec 128) (g : Nat) :
    coefsM seed 3 0 g =
      (fun as => coefsOf (digits g) (joinAns as)) <$> TreeLeaf.queries seed g := by
  rw [map_eq_bind_pure_comp]
  rfl

private theorem setup_frame
    (keep : TreeLeaf.Preserved s u g) (out : Converted .keygen u t g)
    (p : Word) (hp : Safe p) : t.getMem p = s.getMem p := by
  have packet := hp.2.1.1.1
  have tree := hp.2.2
  have buf := hp.1.1
  unfold LeafPoly.OutsideAnswers at buf
  have len : TreeLeaf.calls g ≤ 13 := by unfold TreeLeaf.calls TreeLeaf.size; omega
  exact (out.frame p hp.1).trans (keep.frame p (by omega) (by omega))

theorem refresh (cur : Cursor sk s i co) (hi : i < 412) :
    SimRun Image2752.image s (Top.refresh sk i co) (refreshCost i).steps
      (fun t next c => Refreshed sk s t i next ∧ c = refreshCost i) := by
  unfold Top.refresh refreshCost
  by_cases first : i%12 = 0
  · rw [if_pos first, if_pos first, coefs_eq]
    have pre := LeafAll.through (m := .keygen) (cur.fresh hi first) (by omega) cur.key
    refine (SimRun.map (fun as => coefsOf (digits (i/12)) (joinAns as)) pre).conseq le_rfl ?_
    rintro t next c ⟨as,⟨u,q,keep,out,rfl⟩,rfl⟩ -
    have frame := setup_frame keep out
    refine ⟨⟨⟨?_,_,(converted_for q out).1,rfl⟩,?_,
      (out.regs _ (by decide)).trans keep.link,
      (out.regs _ (by decide)).trans keep.stack,frame⟩,rfl⟩
    · rw [first]
      exact out.first
    · have low (p : Word) (h : p.toNat < 0x2000) : t.getMem p = s.getMem p := by
        apply frame
        unfold Safe LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop Outside
        refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,?_⟩,by omega⟩,by omega⟩
        intro e
        contradiction
      exact ⟨(low _ (by decide)).trans cur.key.lo,(low _ (by decide)).trans cur.key.hi⟩
  · rw [if_neg first, if_neg first]
    refine (SimRun.of_steps_val co (Steps.refl (image := Image2752.image) s)).conseq le_rfl ?_
    rintro t next c ⟨rfl,rfl,rfl⟩ -
    exact ⟨⟨cur.reuse hi first,cur.key,rfl,rfl,fun _ _ => rfl⟩,rfl⟩

#print axioms coefs_eq
#print axioms refresh
end Alias29.U2752.Keygen.LeafSim
