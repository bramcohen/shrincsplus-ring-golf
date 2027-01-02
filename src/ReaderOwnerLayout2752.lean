import ReaderOwnerPrepared2752
import SignLogInstalledOwner2752

/-! R3oOwner2752 §1. Lift the two fixed packet embeddings through a normalized layout. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.LogCap.OwnerPass (Prepared)
open Alias29.U2752.InstalledRows (response)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (layoutDeep upperHiLeaf install_off OwnerFacts)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

abbrev J (D : Finset Query) (p : Place) := (layoutDeep D).leaf.J p

structure Basis (D : Finset Query) where
  carry : Place → (D → Ans) → Fin (newCT 0)
  start : Place → Fin (newCT 0) → MachineState
  rho : ∀ p, (D → Ans) → Equiv.Perm (J D p)
  high : ∀ p (x y : D → Ans), (∀ d ∈ upperHiLeaf (layoutDeep D), x d = y d) →
    carry p x = carry p y
  exterior : ∀ p (x y : D → Ans), (∀ d ∈ (layoutDeep D).leaf.F p,
    (∀ j, (layoutDeep D).leaf.block p j ≠ d) → x d = y d) → rho p x = rho p y

namespace Basis
variable {D : Finset Query} {p : Place} (A : Basis D)

def coord {q : Query} (mem : q ∈ D) (row : row2752 q = some (.leaf p)) : J D p :=
  (⟨⟨q,mem⟩,row⟩ : {d : D // row2752 d.val = some (.leaf p)})

def read (p : Place) (x : D → Ans) : Hash := fun q =>
  if mem : q ∈ D then
    if row : row2752 q = some (.leaf p) then
      x ((layoutDeep D).leaf.block p (A.rho p x (coord mem row)))
    else 0
  else 0

theorem read_fixed (p : Place) (x y : D → Ans)
    (same : ∀ d ∈ (layoutDeep D).leaf.F p, x d = y d) : A.read p x = A.read p y := by
  have eq := A.exterior p x y (fun d hd _ => same d hd)
  funext q
  unfold read
  rw [eq]
  split
  · split
    · exact same _ ((layoutDeep D).leaf.own p _)
    · rfl
  · rfl

def isolated : Isolated (layoutDeep D) := ⟨A.carry,A.read,A.start,A.high,A.read_fixed⟩

def inc (p : Place) (x : D → Ans) : LogRows.R D 0 p ↪ J D p where
  toFun d := A.rho p x (coord (p := p) d.val.property d.property.2.1)
  inj' := by
    intro d e same
    have eq := (A.rho p x).injective same
    exact Subtype.ext (congrArg ((layoutDeep D).leaf.block p) eq)

theorem read_installed (p : Place) (x : D → Ans) (v : J D p → Ans) (d : LogRows.R D 0 p) :
    A.read p (((layoutDeep D).leaf.place p).install x v) d.val.val = v (A.inc p x d) := by
  have eq := A.exterior p (((layoutDeep D).leaf.place p).install x v) x
    (fun q _ away => install_off _ p x v q away)
  unfold read
  rw [dif_pos d.val.property,dif_pos d.property.2.1,eq]
  exact ((layoutDeep D).leaf.place p).fresh x v (A.inc p x d)

variable (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)

def draws (x : D → Ans) : Index ↪ J D p := hdr.draw.trans (A.inc p x)

def cells (x : D → Ans) : Atom ↪ (drawSplit (A.draws hdr x)).N where
  toFun a := ⟨A.inc p x (a.coord one p),by
    rintro ⟨j,e⟩
    exact a.not_draw hdr one ⟨j,(A.inc p x).injective e⟩⟩
  inj' := by
    intro a b eq
    have same := congrArg (fun j : (drawSplit (A.draws hdr x)).N => j.val) eq
    have old : a.coord one p = b.coord one p := (A.inc p x).injective same
    exact Atom.query_inj p (congrArg (fun d : LogRows.R D 0 p => d.val.val) old)

theorem atom_read (x : D → Ans) (v : J D p → Ans) (a : Atom) :
    A.read p (((layoutDeep D).leaf.place p).install x v) (a.query p) =
      ((drawSplit (A.draws hdr x)).equiv v).1 (A.cells hdr one x a) :=
  A.read_installed p x v (a.coord one p)

theorem draw_response (x : D → Ans) (v : J D p → Ans) :
    response p (A.read p (((layoutDeep D).leaf.place p).install x v)) =
      fun j => BitVec.ofFin (((drawSplit (A.draws hdr x)).equiv v).2 j) := by
  funext j
  exact (A.read_installed p x v (hdr.draw j)).trans (draw_read (A.draws hdr x) v j).symm

def facts (x : D → Ans) {w : ℕ} (hw : w = 16 ∨ w = 32 ∨ w = 64) (load : Inputs)
    (ready : ∀ v : J D p → Ans,
      let z := ((drawSplit (A.draws hdr x)).equiv v).1
      let f := A.read p (((layoutDeep D).leaf.place p).install x v)
      let e := A.cells hdr one x
      let M := model w ((number hw load).trans e)
      (∀ a : Atom, f (a.query p) = z (e a)) →
      (M.rootOf z).Good 0 → ¬ M.ovfOf z →
      Prepared f (A.carry p x) (response p f)
        ((M.rootOf z).order 0) (A.start p (A.carry p x))) :
    OwnerFacts A.isolated.row p x := by
  apply A.isolated.facts p x (drawSplit (A.draws hdr x)) hw ((number hw load).trans (A.cells hdr one x))
  refine fun v good ok => ?_
  have run := ready v (A.atom_read hdr one x v) good ok
  rw [A.draw_response hdr x v] at run
  exact run

#print axioms read_fixed
#print axioms isolated
#print axioms read_installed
#print axioms cells
#print axioms atom_read
#print axioms draw_response
#print axioms facts
end Basis
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
