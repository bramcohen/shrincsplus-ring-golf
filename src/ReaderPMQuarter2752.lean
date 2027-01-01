import ReaderPMInstall2752

/-! ReaderPM2752. Retain every word except the twenty per owner. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Uniform2754.Calls.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Sites (p : P) := Fin (4 * owners p)
abbrev Nonces (p : P) := Sites p × Fin 5
abbrev Zeros (p : P) := Sites p → Label × Label

def siteIndex (p : P) (i : Sites p) : Fin 256 :=
  ⟨i.val, by have h := i.isLt; rcases owner_cases p with h' | h' | h' <;> omega⟩

def packets (p : P) (x : Zeros p) : Nonces p ↪ Ring where
  toFun j := quarter (widen (packed p)) (siteIndex p j.1) j.2 (x j.1).1 (x j.1).2
  inj' := by
    intro i j h
    exact Prod.ext (Fin.ext (congrArg (fun r : Ring => r.site.val) h)) (congrArg Ring.nonce h)

theorem valid_packet (p : P) (x : Zeros p) (j : Nonces p) :
    isQuarter (packets p x j) :=
  quarter_ok p _ j.1.isLt _ _ _

variable {D : Finset Query} (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (p : P)

abbrev tupleCells (x : Zeros p) :=
  ringCells (packets p x) (fun j => book _ (valid_packet p x j))

abbrev Tab (d : Finset Query) := ↥d → BitVec 256

def mask (f : Tab D) (q : ↥D) : BitVec 256 :=
  if ∃ r, isQuarter r ∧ ringQuery r = q.val then 0 else f q

def eraseTuple (x : Zeros p) (f : Tab D) (q : ↥D) : BitVec 256 :=
  if ∃ j, tupleCells book p x j = q then 0 else f q

variable {B : Type} (deep : B → Tab D → Zeros p)

def retain (b : B) (f : Tab D) : B × Zeros p × Tab D :=
  let x := deep b (mask f)
  (b, x, eraseTuple book p x f)

def tupleValue (b : B) (f : Tab D) : Nonces p → BitVec 256 :=
  f ∘ tupleCells book p (deep b (mask f))

theorem stable (t : B × Zeros p × Tab D) (b : B) (f g : Tab D)
    (h : retain book p deep b f = t)
    (off : ∀ q, (¬ ∃ j, tupleCells book p t.2.1 j = q) → g q = f q) :
    retain book p deep b g = t := by
  subst t
  let x := deep b (mask f)
  have same : mask g = mask f := by
    funext q
    unfold mask
    split
    · rfl
    · next hn =>
      apply off
      rintro ⟨j,e⟩
      exact hn ⟨packets p x j,valid_packet p x j,congrArg Subtype.val e⟩
  have rest : eraseTuple book p x g = eraseTuple book p x f := by
    funext q
    unfold eraseTuple
    split
    · rfl
    · next hn => exact off q hn
  unfold retain
  rw [same]
  exact congrArg (fun u => (b,x,u)) rest

theorem recorded (t : B × Zeros p × Tab D) (b : B) (f : Tab D)
    (h : retain book p deep b f = t) :
    tupleValue book p deep b f = f ∘ tupleCells book p t.2.1 := by
  subst t
  rfl

#print axioms valid_packet
#print axioms stable
#print axioms recorded
end
end Uniform2752.Reader.PM
