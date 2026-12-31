import HT3LeafSimAdvance
import Top2752Retained

/-! The 412-leaf oracle walk. No first-tip request is part of this
simulation. Every exported triple refers to this branch's own marks. -/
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

def charges : Nat → Nat → ExecCost
  | 0, _ => .zero
  | n+1, i => (visitCost i).add (charges n (i+1))

structure Walked (s t : MachineState) (i : Nat) (ls : List Top.Leaf) : Prop where
  kept : KeptFrame s t i
  final : Finished t
  length : i + ls.length = 412
  triples : ∀ j, j < ls.length → ∀ d,
    Triple t (i+j) ((Top.triples ls).getD j d)

private theorem cons {lf : Top.Leaf} {ls : List Top.Leaf} (hi : i < 412)
    (kept : KeptFrame s u i) (out : Triple u i (Top.triple lf))
    (tail : Walked u t (i+1) ls) : Walked s t i (lf :: ls) := by
  have len := tail.length
  refine ⟨kept.trans tail.kept,tail.final,by rw [List.length_cons]; omega,?_⟩
  intro j hj d
  cases j with
  | zero =>
    change Triple t i (Top.triple lf)
    exact earlier_triple out tail.kept.earlier (by omega) hi
  | succ j =>
    rw [List.length_cons] at hj
    rw [show i+(j+1) = i+1+j by omega]
    exact tail.triples j (by omega) d

private theorem walk_succ (sk : SecretKey) (n i : Nat) (co : List Nat) :
    Top.walk sk (n+1) i co = visit sk i co >>= fun r =>
      List.cons r.2 <$> Top.walk sk n (i+1) r.1 := by
  simp only [Top.walk,visit,map_eq_bind_pure_comp,Function.comp_apply,bind_assoc,pure_bind]
  rfl

theorem walk (one : LeafStep) (n : Nat) (cur : Cursor sk s i co) (stop : i+n = 412) :
    SimRun Image2752.image s (Top.walk sk n i co) (charges n i).steps
      (fun t ls c => Walked s t i ls ∧ c = charges n i) := by
  induction n generalizing i s co with
  | zero =>
    rw [Top.walk]
    refine (SimRun.of_steps_val ([] : List Top.Leaf) (Steps.refl (image := Image2752.image) s)).conseq
      le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ -
    exact ⟨⟨⟨rfl,rfl,fun _ _ _ => rfl⟩,cur.done stop,stop,by simp⟩,rfl⟩
  | succ n ih =>
    have hi : i < 412 := by omega
    rw [walk_succ,charges]
    refine (SimRun.bind (visit_sim one cur hi)
      (ideal₂ := fun r => List.cons r.2 <$> Top.walk sk n (i+1) r.1)
      (m₂ := (charges n (i+1)).steps)
      (P₂ := fun u r _ t ls c => ∃ rest, (Walked u t (i+1) rest ∧
        c = charges n (i+1)) ∧ ls = r.2 :: rest) ?_).conseq le_rfl ?_
    · intro u r c a _
      exact SimRun.map (List.cons r.2) (ih a.1 (by omega))
    · rintro t _ _ ⟨u,r,_,_,⟨_,kept,out,rfl⟩,_,⟨rest,⟨q,rfl⟩,rfl⟩,_,rfl⟩ -
      exact ⟨cons hi kept out q,rfl⟩

#print axioms walk
end Alias29.U2752.Keygen.LeafSim
