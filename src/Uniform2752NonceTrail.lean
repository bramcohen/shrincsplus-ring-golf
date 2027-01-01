import Uniform2752NoncePortPool

/-! Separate consecutive menu reads by physical row and degree. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

def wireLabel (x : Alphabet) : Label := ⟨x.val,by omega⟩

def stepPort (p : P) (r : Fin 2) (s : Fin 256) (i : ℕ) : Port where
  toFun x := unary (widen (packed p)) r s ⟨6-i,by omega⟩ (wireLabel x)
  inj' := fun _ _ eq => Fin.ext (congrArg (fun u : Ring => u.x.val) eq)

def joinPacket (p : P) (s : Fin 128) (x y : Alphabet) :=
  half (widen (packed p)) s (wireLabel x) (wireLabel y)

def joinPort (p : P) (s : Fin 128) (b : Bool) (y : Alphabet) : Port where
  toFun x := if b then joinPacket p s y x else joinPacket p s x y
  inj' := by
    intro x z eq
    cases b
    · exact Fin.ext (congrArg (fun u : Ring => u.x.val) eq)
    · exact Fin.ext (congrArg (fun u : Ring => u.y.val) eq)

variable (p : P) (r : Fin 2) (s : Fin 256)
def trail : ℕ → List Port
  | 0 => []
  | i+1 => stepPort p r s i :: trail i

theorem trailLength (i : ℕ) : (trail p r s i).length = i := by
  induction i <;> simp_all [trail]

theorem trailMem (i : ℕ) {u : Port} (h : u ∈ trail p r s i) :
    ∃ j < i, u = stepPort p r s j := by
  induction i with
  | zero => simp [trail] at h
  | succ i ih =>
    rw [trail,List.mem_cons] at h
    rcases h with e | h
    · exact ⟨i,Nat.lt_succ_self _,e⟩
    obtain ⟨j,hj,e⟩ := ih h
    exact ⟨j,by omega,e⟩

theorem sepStep (i : ℕ) (hi : i < 7) (u : Port) (hu : u ∈ trail p r s i) :
    sep (stepPort p r s i) u := by
  obtain ⟨j,hj,rfl⟩ := trailMem p r s i hu
  intro x y eq
  have e : 6-i = 6-j := congrArg (fun a : Ring => a.degree.val) eq
  omega

theorem trailPair (i : ℕ) (hi : i ≤ 7) : (trail p r s i).Pairwise sep := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    rw [trail,List.pairwise_cons]
    exact ⟨sepStep p r s i hi,ih (by omega)⟩

def quarterPlan (i : ℕ) (hi : i < 7) : Plan where
  now _ := stepPort p 1 s i
  path _ := trail p 1 s i
  depth _ := by rw [trailLength]; omega
  pair _ := trailPair p 1 s i hi.le
  prior _ u hu _ := sepStep p 1 s i hi u hu

variable (t : Fin 128) (b : Bool) (f : Bool → Alphabet)

def paired : Plan where
  now c := joinPort p t b (f c)
  path _ := trail p 1 s 7
  depth _ := by rw [trailLength]; decide
  pair _ := trailPair p 1 s 7 le_rfl
  prior := by
    intro _ u hu c
    obtain ⟨j,_,rfl⟩ := trailMem p 1 s 7 hu
    intro x y eq
    have e := congrArg Ring.row eq
    cases b <;> change (0 : Fin 2) = 1 at e <;> contradiction

def halfSite (t : Fin 128) : Fin 256 := ⟨t.val,by omega⟩

def route (i : ℕ) (c : Bool) :=
  trail p 0 (halfSite t) i ++ joinPort p t b (f c) :: trail p 1 s 7

theorem sepRoute (i : ℕ) (hi : i < 7) (c : Bool) (u : Port) (hu : u ∈ route p s t b f i c) :
    sep (stepPort p 0 (halfSite t) i) u := by
  rcases List.mem_append.mp hu with h | h
  · exact sepStep p 0 (halfSite t) i hi u h
  rcases List.mem_cons.mp h with rfl | h
  · intro x y eq
    have e := congrArg (fun a : Ring => a.degree.val) eq
    cases b <;> change 6-i = 7 at e <;> omega
  obtain ⟨j,_,rfl⟩ := trailMem p 1 s 7 h
  intro x y eq
  have e : (0 : Fin 2) = 1 := congrArg Ring.row eq
  contradiction

theorem routePair (i : ℕ) (hi : i ≤ 7) (c : Bool) : (route p s t b f i c).Pairwise sep := by
  induction i with
  | zero =>
    exact List.pairwise_cons.mpr ⟨fun u h => (paired p s t b f).prior c u h c,
      trailPair p 1 s 7 le_rfl⟩
  | succ i ih =>
    exact List.pairwise_cons.mpr ⟨sepRoute p s t b f i hi c,ih (by omega)⟩

def halfPlan (i : ℕ) (hi : i < 7) : Plan where
  now _ := stepPort p 0 (halfSite t) i
  path := route p s t b f i
  depth _ := by simp only [route,List.length_append,List.length_cons,trailLength]; omega
  pair := routePair p s t b f i hi.le
  prior c u hu _ := sepRoute p s t b f i hi c u hu

#print axioms trailLength
#print axioms trailMem
#print axioms sepStep
#print axioms trailPair
#print axioms sepRoute
#print axioms routePair
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
