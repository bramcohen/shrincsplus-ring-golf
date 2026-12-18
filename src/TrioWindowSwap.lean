import TrioWindowRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
def unpack : Path ≃ Wire × Fin 4 := Trio.relabel.symm.trans (Equiv.prodCongr Trio.Joint.labels (Equiv.refl _))
theorem unpackFirst (p : Path) : (unpack p).1 = wire p := rfl
def low (v : Wire) : Suf := ⟨v.val%32768,Nat.mod_lt _ (by decide)⟩
def replace (v : Wire) (x : Suf) : Wire :=
  ⟨32768*(v.val/32768)+x.val,by have := v.isLt; have := x.isLt; omega⟩
theorem lowReplace (v : Wire) (x : Suf) : low (replace v x)=x := by
  apply Fin.ext
  have := x.isLt
  change (32768*(v.val/32768)+x.val)%32768=x.val
  omega
theorem replaceTwice (v : Wire) (x : Suf) : replace (replace v x) (low v)=v := by
  apply Fin.ext
  have := x.isLt
  change 32768*((32768*(v.val/32768)+x.val)/32768)+v.val%32768=v.val
  omega
def switchPath (p : Path) (x : Suf) := unpack.symm (replace (wire p) x,(unpack p).2)
theorem switchWire (p : Path) (x : Suf) : wire (switchPath p x) = replace (wire p) x := by
  rw [←unpackFirst,switchPath,Equiv.apply_symm_apply]
theorem switchTwice (p : Path) (x : Suf) : switchPath (switchPath p x) (low (wire p))=p := by
  apply unpack.injective
  unfold switchPath
  rw [Equiv.apply_symm_apply,←unpackFirst (unpack.symm _),Equiv.apply_symm_apply]
  rw [replaceTwice,←unpackFirst]

variable {I : Type} [DecidableEq I] (D : Finset I)
def switch (B : I → Path) (x : I → Suf) (j : I) := if j ∈ D then B j else switchPath (B j) (x j)
def undo (B : I → Path) (x : I → Suf) (j : I) := if j ∈ D then x j else low (wire (B j))
def swapDraw (z : (I → Path) × (I → Suf)) := (switch D z.1 z.2,undo D z.1 z.2)
theorem involutive : Function.Involutive (swapDraw D) := by
  rintro ⟨B,x⟩
  apply Prod.ext <;> funext j <;> by_cases hj : j ∈ D <;>
      simp [swapDraw,switch,undo,hj,switchTwice,switchWire,lowReplace]

theorem averageSwitch [Fintype I] (f : (I → Path) → ℚ) :
    umean (I → Path) f =
      umean (I → Path) (fun B => umean (I → Suf) (fun x => f (switch D B x))) := by
  let e : Equiv ((I → Path) × (I → Suf)) ((I → Path) × (I → Suf)) :=
    ⟨swapDraw D,swapDraw D,involutive D,involutive D⟩
  have h := umean_equiv e (fun z => f z.1)
  rw [umean_prod_fst,umean_prod] at h
  exact h.symm
#print axioms averageSwitch
end Window
end
end Short2755.Primary.TrioCross
