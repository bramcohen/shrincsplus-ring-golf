import ReaderOwnerTransfer2752
import SignLogCapChildPhysicalRoot2752

-- SignLogOwnerActiveLabels2752.md
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open scoped Classical
set_option autoImplicit false
variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height} {i d k j : ℕ}

set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

def layer16 (L : Inputs) : OwnerLayer 1 3 :=
  let x4 := leaves L (ownerWidth .four) 4 (by decide)
  let x3 := x4.step (by decide) (by decide) 8 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers16 (a : Access p f s L e z .four) :
    Transfers .four a (layer16 L) := by
  have t4 := transferLeaves .four a
  have t3 := transferStep (d := 3) (k := 0) (b := 8) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 1) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 2) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers16

def layer32 (L : Inputs) : OwnerLayer 1 4 :=
  let x5 := leaves L (ownerWidth .five) 5 (by decide)
  let x4 := x5.step (by decide) (by decide) 8 (by decide) 162 162 (by decide)
  let x3 := x4.step (by decide) (by decide) 4 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers32 (a : Access p f s L e z .five) :
    Transfers .five a (layer32 L) := by
  have t5 := transferLeaves .five a
  have t4 := transferStep (d := 4) (k := 0) (b := 8) (old := 162) (cap := 162)
    t5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t3 := transferStep (d := 3) (k := 1) (b := 4) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 2) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 3) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers32

def layer64 (L : Inputs) : OwnerLayer 1 5 :=
  let x6 := leaves L (ownerWidth .six) 6 (by decide)
  let x5 := x6.step (by decide) (by decide) 8 (by decide) 77 77 (by decide)
  let x4 := x5.step (by decide) (by decide) 4 (by decide) 162 162 (by decide)
  let x3 := x4.step (by decide) (by decide) 4 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers64 (a : Access p f s L e z .six) :
    Transfers .six a (layer64 L) := by
  have t6 := transferLeaves .six a
  have t5 := transferStep (d := 5) (k := 0) (b := 8) (old := 77) (cap := 77)
    t6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t4 := transferStep (d := 4) (k := 1) (b := 4) (old := 162) (cap := 162)
    t5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t3 := transferStep (d := 3) (k := 2) (b := 4) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 3) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 4) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers64

def fixedPorts (L : Inputs) : (h : Height) → Ports h.count ↪ Atom
  | .four => (layer16 L).ports
  | .five => (layer32 L).ports
  | .six => (layer64 L).ports

def fixedModel (h : Height) (L : Inputs) (e : Atom ↪ Q) : RootModel Q Label 0 :=
  model h.count ((fixedPorts L h).trans e)

theorem bothRows (a : Access p f s L e z h) {X : OwnerLayer 1 k} (agree : Transfers h a X)
    (count : h.count = 2*2^k) {xs ys : List Label}
    (l : X.evaluate 0 (by decide) e z = some xs) (r : X.evaluate 1 (by decide) e z = some ys) :
    ∃ tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s,
      ((a.data tips).rows 2).evalPhys f = some xs ∧ ((a.data tips).rows 3).evalPhys f = some ys := by
  obtain ⟨lc,leval⟩ := agree 0 (by decide) xs l
  obtain ⟨rc,reval⟩ := agree 1 (by decide) ys r
  obtain ⟨input,high⟩ := a.high
  have tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s := by
    apply tipDistinct a.read a.pos a.loads high
    intro o lo
    by_cases cut : o.val < 2^k
    · exact lc o (by simp) (by simpa using cut)
    · exact rc o (by simpa using Nat.le_of_not_gt cut) (by rw [count] at lo; exact lo)
  exact ⟨tips,leval tips,reval tips⟩

theorem Access.rows (a : Access p f s L e z h) {xs ys : List Label}
    (l : (fixedModel h L e).left.evalPhys z = some xs)
    (r : (fixedModel h L e).right.evalPhys z = some ys) :
    ∃ tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s,
      ((a.data tips).rows 2).evalPhys f = some xs ∧ ((a.data tips).rows 3).evalPhys f = some ys := by
  cases h
  · exact bothRows a (transfers16 a) (by decide) l r
  · exact bothRows a (transfers32 a) (by decide) l r
  · exact bothRows a (transfers64 a) (by decide) l r

theorem Access.raw (a : Access p f s L e z h)
    (good : ((fixedModel h L e).rootOf z).Good 0) :
    ∃ tips : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.TipUnique h f s,
      (a.data tips).root.rawPhys f = (fixedModel h L e).rawPhys z := by
  obtain ⟨xs,ys,l,r,_⟩ := (fixedModel h L e).good_no_twins z good
  obtain ⟨tips,pl,pr⟩ := a.rows (h := h) l r
  refine ⟨tips,?_⟩
  rw [(fixedModel h L e).rawPhys_some z xs ys l r,
    (a.data tips).root.rawPhys_some f xs ys pl pr] <;> rfl

theorem Access.root (a : Access p f s L e z h)
    (good : ((fixedModel h L e).rootOf z).Good 0) (ok : ¬ (fixedModel h L e).ovfOf z) :
    ∃ A : Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed.Data h f s,
      A.root.rootOf f = (fixedModel h L e).rootOf z ∧
      (A.root.rootOf f).Good 0 ∧ ¬ A.root.ovfOf f := by
  obtain ⟨tips,eq⟩ := a.raw good
  refine ⟨a.data tips,?_,?_,?_⟩
  · unfold RootModel.rootOf
    rw [eq]
  · unfold RootModel.rootOf
    rw [eq]
    exact good
  · unfold RootModel.ovfOf
    rw [eq]
    exact ok

end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
