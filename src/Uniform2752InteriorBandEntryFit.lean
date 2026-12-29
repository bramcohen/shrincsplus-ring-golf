import Uniform2752InteriorBandRow
import Uniform2752InteriorBandTargets

/-! Physical targets for plain, free and forced rows. A missing
row or destination has zero allowance. Matrix rows in the input
list are visited from block ten down to block zero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def rates (den : ℕ) (m : Bool) (e : Entry) : Allowance :=
  if m then ⟨(e.x:ℚ)/den,(e.y:ℚ)/den,(e.z:ℚ)/den⟩
  else ⟨(e.a:ℚ)/den,(e.b:ℚ)/den,(e.t:ℚ)/den⟩

def plus (a b : Allowance) : Allowance :=
  ⟨a.left+b.left,a.right+b.right,a.tail+b.tail⟩

def fees (den h : ℕ) (m : Bool) : List Entry → Allowance
  | [] => ⟨0,0,0⟩
  | e::es => if h = e.h then plus (rates den m e) (fees den h m es) else fees den h m es

/-- Block, flag, local mode, compressed incoming and outgoing
counts, admission bit. A physical pair sums both response classes
separately after scaling the grouped counts. -/
abbrev PhysicalRow := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Pair

def EntryFit (den : ℕ) (blocks : List BlockIn) (phys : PhysicalRow) : Prop :=
  ∀ b, ∀ B ∈ blocks[b]?, ∀ fi ∈ B.flags, ∀ p ∈ (0,fi.plain)::fi.locals,
    ∀ c h m, Fits (phys (10-b) fi.f p.1 c h m) (fees den h m (p.2.getD c []))

def MixFit (front : ℕ) (blocks : List BlockIn) (H : ℕ → ℕ → ℕ → ℚ) : Prop :=
  ∀ B ∈ blocks, B.first = true → ∀ fi ∈ B.flags, ∀ c d,
    H fi.f c d ≤ (((fi.mix.getD c []).getD d 0 : ℕ) : ℚ) / front

theorem MixFit.target {front : ℕ} {blocks : List BlockIn} {H : ℕ → ℕ → ℕ → ℚ}
    (fit : MixFit front blocks H) : MixTarget front blocks H := by
  intro B hB first fi hf c row hr d
  have h := fit B hB first fi hf c d
  have eq : fi.mix[c]? = some row := hr
  simpa only [List.getD,eq,Option.getD_some] using h

def addPair (a b : ℚ × ℚ) := (a.1 + b.1,a.2 + b.2)

def contribution (L R : QVec) (e : Entry) : ℚ × ℚ :=
  let l := qat L e.h
  let r := qat R e.h
  let fresh := (e.x:ℚ)*l.1 + e.y*r.1 + e.z*max l.1 r.1
  (e.a*l.1 + e.b*r.1 + e.t*max l.1 r.1 + fresh,
   e.a*l.2 + e.b*r.2 + e.t*max l.2 r.2 + fresh)

theorem adv_cons (L R : QVec) (e : Entry) (es : List Entry) :
    qadvRow L R (e::es) = addPair (contribution L R e) (qadvRow L R es) := by
  let step := fun p f => addPair p (contribution L R f)
  have fold (ls : List Entry) (a b : ℚ × ℚ) :
      ls.foldl step (addPair a b) = addPair a (ls.foldl step b) := by
    induction ls generalizing b with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      simp [step,addPair,add_assoc]
  have eq (ls : List Entry) : qadvRow L R ls = ls.foldl step (0,0) := by
    unfold qadvRow
    simp only [step,contribution,addPair,add_assoc]
  rw [eq,eq,List.foldl_cons]
  have comm : step (0,0) e = addPair (contribution L R e) (0,0) := by simp [step,addPair]
  rw [comm,fold]

#print axioms MixFit.target
#print axioms adv_cons
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
