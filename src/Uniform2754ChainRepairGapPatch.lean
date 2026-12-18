import Uniform2754ChainRepairGapRanked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {k : Fin 3}
def patchCore (t : ℕ) (z y : Core k) : Core k :=
  (z.1,fun i => if i.val<t then z.2 i else y.2 i)

theorem double (t : ℕ) (z y : Core k) :
    patchCore t (patchCore t z y) (patchCore t y z)=z := by
  refine Prod.ext rfl ?_
  funext i
  unfold patchCore
  dsimp only
  split <;> rfl

def swapCore (k : Fin 3) (t : ℕ) : Core k × Core k ≃ Core k × Core k where
  toFun x := (patchCore t x.1 x.2,patchCore t x.2 x.1)
  invFun x := (patchCore t x.1 x.2,patchCore t x.2 x.1)
  left_inv x := Prod.ext (double ..) (double ..)
  right_inv x := Prod.ext (double ..) (double ..)

theorem patchAvg (t : ℕ) (f : Core k → ℚ) :
    avg f = avg fun z => avg (fun y => f (patchCore t z y)) := by
  let : Nonempty (Core k) := ⟨(draw k (Classical.arbitrary _)).1⟩
  have h := avgCongr (swapCore k t) (fun x => f x.1)
  rw [avgProd (A:=Core k) (B:=Core k),avgProd (A:=Core k) (B:=Core k)] at h
  simp only [avgConst,swapCore,Equiv.coe_fn_symm_mk] at h
  exact h

theorem patchPrefix (t : ℕ) (z y : Core k) :
    Prefix t (routeOf k z) (routeOf k (patchCore t z y)) := by
  have bits (i) (h : i<t) :
      (routeOf k z).dir i=(routeOf k (patchCore t z y)).dir i := by
    simp [routeOf,patchCore,h]
  refine ⟨?_,bits⟩
  intro i e
  induction i with
  | zero => rfl
  | succ i ih => rw [Path.follows,Path.follows,ih (by omega),bits i (by omega)]

theorem coreUnique (k : Fin 3) : Function.Injective (routeOf k) := by
  intro x y e
  apply (canonical k).2
  · apply Fin.ext;rw [←(canonical k).1,←(canonical k).1,e]
  intro i _
  rw [e]

def fromPath (k : Fin 3) (a : Path) : Core k :=
  let : Nonempty (Core k) := ⟨(draw k (Classical.arbitrary _)).1⟩
  Function.invFun (routeOf k) a

theorem fromRoute (k : Fin 3) (x : Core k) : fromPath k (routeOf k x)=x := by
  let : Nonempty (Core k) := ⟨(draw k (Classical.arbitrary _)).1⟩
  unfold fromPath
  exact Function.leftInverse_invFun (coreUnique k) x
#print axioms patchAvg
#print axioms patchPrefix
#print axioms fromRoute
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
