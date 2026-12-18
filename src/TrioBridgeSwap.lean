import TrioWindowTransfer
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
namespace Middle
abbrev Digit := Fin 2048
def low (v : Wire) : Digit := ⟨v.val/32768%2048,Nat.mod_lt _ (by decide)⟩
def replace (v : Wire) (x : Digit) : Wire :=
  ⟨67108864*(v.val/67108864)+32768*x.val+v.val%32768,by have := v.isLt; have := x.isLt; omega⟩
theorem read (v : Wire) (x : Digit) : (replace v x).val/32768 = 2048*(v.val/67108864)+x.val := by
  unfold replace
  simp only
  omega
theorem old (v : Wire) (x : Digit) : (replace v x).val/67108864=v.val/67108864 := by
  have := x.isLt
  unfold replace
  simp only
  omega
theorem lowReplace (v : Wire) (x : Digit) : low (replace v x)=x := by
  apply Fin.ext
  unfold low
  simp only [read]
  have := x.isLt
  omega
theorem replaceTwice (v : Wire) (x : Digit) : replace (replace v x) (low v)=v := by
  apply Fin.ext
  have h := old v x
  have e : (replace v x).val%32768=v.val%32768 := by
    unfold replace
    simp only
    omega
  change 67108864*((replace v x).val/67108864)+32768*(v.val/32768%2048)+(replace v x).val%32768=v.val
  rw [h,e]
  omega
def switchPath (p : Path) (x : Digit) := unpack.symm (replace (wire p) x,(unpack p).2)
theorem switchWire (p : Path) (x : Digit) : wire (switchPath p x) = replace (wire p) x := by
  rw [←unpackFirst,switchPath,Equiv.apply_symm_apply]
theorem switchTwice (p : Path) (x : Digit) : switchPath (switchPath p x) (low (wire p))=p := by
  apply unpack.injective
  unfold switchPath
  rw [Equiv.apply_symm_apply,←unpackFirst (unpack.symm _),Equiv.apply_symm_apply]
  rw [replaceTwice,←unpackFirst]

variable {I : Type} [DecidableEq I] (D : Finset I)
def switch (B : I → Path) (x : I → Digit) (j : I) := if j ∈ D then B j else switchPath (B j) (x j)
def undo (B : I → Path) (x : I → Digit) (j : I) := if j ∈ D then x j else low (wire (B j))
def swapDraw (z : (I → Path) × (I → Digit)) := (switch D z.1 z.2,undo D z.1 z.2)
theorem involutive : Function.Involutive (swapDraw D) := by
  rintro ⟨B,x⟩
  apply Prod.ext <;> funext j <;> by_cases hj : j ∈ D <;>
      simp [swapDraw,switch,undo,hj,switchTwice,switchWire,lowReplace]

theorem averageSwitch [Fintype I] (f : (I → Path) → ℚ) :
    umean (I → Path) f =
      umean (I → Path) (fun B => umean (I → Digit) (fun x => f (switch D B x))) := by
  let e : Equiv ((I → Path) × (I → Digit)) ((I → Path) × (I → Digit)) :=
    ⟨swapDraw D,swapDraw D,involutive D,involutive D⟩
  have h := umean_equiv e (fun z => f z.1)
  rw [umean_prod_fst,umean_prod] at h
  exact h.symm
#print axioms averageSwitch
end Middle
end Window
end
end Short2755.Primary.TrioCross
