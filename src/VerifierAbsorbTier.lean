import VerifierAbsorbTurn

/-! Iterate the verified loop body over any prefix of a tier.
Each digit sees the endpoint bank produced by its predecessors. -/
namespace Alias29.U2752.Verifier.Absorb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

def Trace (h : Hash) (u z : MachineState) (base n : Nat) :=
  ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(base+21*n)) u) =
    (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (base+153*n) n

def count (l : Fin 4) (v : Draw.Entry l.val) (k : Nat) :=
  if h : k < 9 then digit l v ⟨k,h⟩ else 0

def calls (l : Fin 4) (v : Draw.Entry l.val) (g : Tier) (m : Nat) :=
  ∑ j ∈ Finset.range m, count l v (g.head.val+j)

def ends (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (g : Tier) (ys : Ends) (m : Nat) :=
  (List.range m).foldl (fun zs j =>
    if hi : g.head.val+j < 9 then appendEnd h s l v ⟨g.head.val+j,hi⟩ zs else zs) ys

def Tier.length (g : Tier) := g.stop - g.head.val

variable {s u t z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {ys : Ends} {h : Hash}

attribute [local irreducible] image Riscv.execute appendEnd

theorem Trace.trans {a b m n : Nat} (f : Trace h u t a m) (r : Trace h t z b n) :
    Trace h u z (a+b) (m+n) := by
  unfold Trace at *
  intro fuel
  rw [show fuel+(a+b+21*(m+n)) = fuel+(b+21*n)+(a+21*m) by omega,
    f,r,charge_charge,show a+153*m+(b+153*n) = a+b+153*(m+n) by omega]

theorem Trace.steps {a : Nat} (go : Steps image u a a t) (h : Hash) : Trace h u t a 0 := by
  intro fuel
  simp only [Nat.mul_zero,Nat.add_zero,go.execute,evalWithAnswerFn_map]

theorem runPrefix (d : Live s u l v g g.head.val ys) (h : Hash)
    (m : Nat) (cap : g.head.val+m ≤ g.stop) :
    ∃ z, Frame u z l g.head.val (g.head.val+m) ∧
      Live s z l v g (g.head.val+m) (ends h s l v g ys m) ∧ Trace h u z (55*m) (calls l v g m) := by
  induction m with
  | zero =>
    refine ⟨u,⟨.refl _ _,fun _ _ _ => rfl⟩,d,?_⟩
    simp only [calls,Finset.range_zero,Finset.sum_empty,Nat.mul_zero]
    exact Trace.steps (.refl u) h
  | succ m ih =>
    obtain ⟨t,f,a,go⟩ := ih (by omega)
    have ok : g.head.val+m < 9 := by have := g.bounds; omega
    let i : Fin 9 := ⟨g.head.val+m,ok⟩
    obtain ⟨z,fr,b,run⟩ := turn (i := i) a (by unfold i; simp) (by unfold i; simp; omega) h
    have bill : calls l v g (m+1) = calls l v g m + digit l v i := by
      rw [calls,Finset.sum_range_succ,count,dif_pos ok]
      rfl
    have next : ends h s l v g ys (m+1) = appendEnd h s l v i (ends h s l v g ys m) := by
      rw [ends,List.range_succ,List.foldl_append,List.foldl_cons,dif_pos ok]
      rfl
    have trip : Trace h t z 55 (digit l v i) := run
    rw [bill,next,Nat.mul_succ]
    exact ⟨z,f.trans fr (by omega) (by omega),b,go.trans trip⟩

theorem run (d : Live s u l v g g.head.val ys) (h : Hash) :
    ∃ z, Frame u z l g.head.val g.stop ∧
      Live s z l v g g.stop (ends h s l v g ys g.length) ∧
      Trace h u z (55*g.length) (calls l v g g.length) := by
  have done : g.head.val + g.length = g.stop := Nat.add_sub_of_le g.bounds.1.le
  have out := runPrefix d h g.length done.le
  rw [done] at out
  exact out

end Alias29.U2752.Verifier.Absorb
