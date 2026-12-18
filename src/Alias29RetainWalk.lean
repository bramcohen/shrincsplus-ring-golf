import Alias29RetainNode
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}
def Valid (xs : List Value) := ∀ y ∈ xs, Legal y ∧ InLeaf 3 (toNode y)

def walk (sk : SecretKey) : Nat → Nat → List Nat → List Value → Book → OracleComp HashSpec (List Value × Book)
  | 0,_,_,xs,b => pure (xs,b)
  | k+1,i,co,xs,b => (topOps sk fullNode).prepare i co >>= fun a => savedNode i a >>= fun v =>
      walk sk k (i+1) a (xs++[v.1]) (b++[v.2])

theorem forget (sk : SecretKey) (k i : Nat) (co : List Nat) (xs : List Value) (b : Book) :
    Prod.fst <$> walk sk k i co xs b = (topOps sk fullNode).loop k i co xs := by
  induction k generalizing i co xs b with
  | zero => simp [walk,Routines.loop]
  | succ k ih =>
    rw [walk,Routines.loop,map_bind]
    refine bind_congr fun a => ?_
    rw [map_bind]
    simp only [ih]
    have proj : Prod.fst <$> savedNode i a = (topOps sk fullNode).node i a := by
      rw [savedNode,Functor.map_map]
      exact Sparse.projection _ _
    rw [←proj,map_eq_bind_pure_comp,bind_assoc]
    simp
theorem loopRun {b : Book} {old : List Nat} (st : Stored i t b) (k : Nat) (h : Inv .sign sk s t i xs)
    (all : Valid xs) (eq : i+k = 412) (pc : t.pc = nextPC .sign i) (w : Warm (topOps sk fullNode) t i old) :
    SimRun Sign.image t (walk sk k i old xs b) (bladeFuel k i) (fun u ys c =>
      u.pc = pos .sign 70 ∧ Inv .sign sk s u 412 ys.1 ∧ Valid ys.1 ∧ Stored 412 u ys.2 ∧ paid k i c) := by
  induction k generalizing i t old xs b with
  | zero =>
    have e : i=412 := by omega
    subst i
    rw [walk]
    refine (SimRun.of_steps_val (xs,b) (Steps.refl t)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,h,all,st,by unfold paid Cash;decide⟩
  | succ k ih =>
    have hi : i < 412 := by omega
    rw [nextPC,if_pos hi] at pc
    rw [walk]
    have f : bladeFuel (k+1) i = prepFuel i + 60537 + bladeFuel k (i+1) := by
      unfold bladeFuel prepFuel
      rw [advance hi]
      omega
    refine SimRun.splice (prepRound h hi pc w) (by omega) ?_
    rintro u co a ⟨pcu,hu,x,tape,eq0,fee⟩ ha
    refine SimRun.splice (oneLeaf hu hi pcu x tape) (by omega) ?_
    rintro v val b ⟨pcv,hv,wv,legal,eq1,sl,fee'⟩ hb
    have seen : Valid (xs++[val.1]) := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact all y h
      · rw [List.mem_singleton] at h;exact h.symm ▸ legal
    refine (ih ((st.keep (eq0.trans eq1) hi.le).append sl) hv seen (by omega) pcv wv).conseq (by omega) ?_
    rintro z ys c ⟨pcz,hz,ok,stz,cy⟩ _
    exact ⟨pcz,hz,ok,stz,sumFee hi fee fee' cy⟩

#print axioms loopRun
end
end Alias29.Images.Tree.Retain
