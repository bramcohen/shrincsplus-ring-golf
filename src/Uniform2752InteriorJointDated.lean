import Uniform2752InteriorJointResidual
import Uniform2752InteriorBandEnds
import Uniform2752InteriorBandAssembly

/-! JointDated2752. The local operation window is after the first date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
noncomputable section

structure Flag where
  f : Nat
  plain : Uniform2752InteriorBandMatrix.MatIn
  free : Nat → Uniform2752InteriorBandMatrix.MatIn
  forced : Nat → Option Uniform2752InteriorBandMatrix.MatIn
  mix : List (List Nat)

structure Data where
  den : Nat
  T0 : Vec
  T4 : Vec
  flags : Nat → List Flag

def mk : Uniform2752InteriorBandMatrix.Consts := ⟨2^88,16,32,3963617280⟩

def emit (c : Case) (b : Nat) (x : Flag) (l : Nat) :
    List (Nat × Uniform2752InteriorBandMatrix.MatIn) :=
  let j := c.2.2
  let day := 4*b+l
  let d := day-j
  if j < day ∧ day ≤ j + (if c.1 then 2 else 6) then
    (d,x.free l) :: (match x.forced l with
      | none => []
      | some op => [(d+6,op)])
  else []

def flagSrc (c : Case) (b : Nat) (x : Flag) : Uniform2752InteriorBandMatrix.FlagSrc where
  f := x.f
  plain := x.plain
  locals := (List.range 4).flatMap (emit c b x)
  mix := if b = c.2.2/4 then x.mix else []

def block (c : Case) (a : Data) (b : Nat) : Uniform2752InteriorBandMatrix.BlockSrc where
  first := decide (b = c.2.2/4)
  flags := (a.flags b).map (flagSrc c b)

def inputs (k : Fin 3) (q : ℕ) (c : Case) (a : Data) : Inputs where
  den := a.den
  front := 2^231
  T0 := a.T0
  T4 := a.T4
  blocks := ((List.range 11).reverse.map (block c a)).map (Uniform2752InteriorBandMatrix.toBlock mk)
  initial := (List.range 29).map (Boundary.binomial (16*2^k.val) q)

abbrev Supply := Fin 3 → ℕ → Case → ℕ → Data
def kernel (s : Supply) : Kernel := fun k q c prev =>
  ((inputs k q c (s k q c prev)).roundedValue).getD 0

theorem noLocals (c : Case) (b : Nat) (x : Flag) (h : b < c.2.2/4) :
    (flagSrc c b x).locals = [] := by
  have stop (l : Nat) (hl : l < 4) : emit c b x l = [] := by
    simp [emit, show ¬ c.2.2 < 4*b+l by omega]
  simp [flagSrc, show List.range 4 = [0,1,2,3] by rfl, stop 0 (by decide),
    stop 1 (by decide), stop 2 (by decide), stop 3 (by decide)]

theorem cleanLow (c : Case) (a : Data) (b : Nat) (h : b < c.2.2/4) :
    cleanSource true (block c a b) = true := by
  have all : (block c a b).flags.all (fun f => f.locals.isEmpty) = true := by
    apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    rw [noLocals c b x h]
    rfl
  simp only [cleanSource, Bool.true_and, all, Bool.or_true]

def walk (c : Case) (a : Data) (n : Nat) (bit : Bool) :=
  ((List.range n).reverse.map (block c a)).foldl cleanSource bit

theorem walkStep (c : Case) (a : Data) (n : Nat) (bit : Bool) :
    walk c a (n+1) bit = walk c a n (cleanSource bit (block c a n)) := by
  simp [walk, List.range_succ]

theorem suffix (c : Case) (a : Data) (n : Nat) (h : n ≤ c.2.2/4) :
    walk c a n true = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walkStep,cleanLow c a n (by omega),ih (by omega)]

theorem through (c : Case) (a : Data) (n : Nat) (h : c.2.2/4 < n) (bit : Bool) :
    walk c a n bit = true := by
  induction n generalizing bit with
  | zero => omega
  | succ n ih =>
    rw [walkStep]
    by_cases e : n = c.2.2/4
    · have reset : cleanSource bit (block c a n) = true := by
        simp [cleanSource, block, e]
      rw [reset]
      exact suffix c a n e.le
    · exact ih (by omega) _

theorem initial (k : Fin 3) (q : ℕ) (c : Case) (a : Data) :
    Boundary.Initial (16*2^k.val) q (inputs k q c a).initial := by
  constructor
  · simp [inputs]
  · intro i hi
    simp only [inputs]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

theorem recurs (k : Fin 3) (q : ℕ) (c : Case) (a : Data)
    (hc : c ∈ cases selected k q) :
    let p := inputs k q c a
    RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial := by
  have date : c.2.2 < 28 := (mem_Ico.mp (mem_cases.mp hc).1).2
  simp only [inputs]
  apply (sourceRecur mk _ _ _ _ _ _).mpr
  exact through c a 11 (by omega) true

theorem receipt (s : Supply) (k : Fin 3) (q : ℕ) (c : Case)
    (hc : c ∈ cases selected k q) :
    let p := inputs k q c (s k q c (previous k q c))
    RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial ∧
      p.roundedValue = some (kernel s k q c (previous k q c)) := by
  let p := inputs k q c (s k q c (previous k q c))
  have h := recurs k q c (s k q c (previous k q c)) hc
  refine ⟨h,?_⟩
  obtain ⟨x,hx,_⟩ := h
  change p.roundedValue = some (p.roundedValue.getD 0)
  change p.roundedValue = some x at hx
  rw [hx] <;> rfl

#print axioms noLocals
#print axioms cleanLow
#print axioms walkStep
#print axioms suffix
#print axioms through
#print axioms initial
#print axioms recurs
#print axioms receipt
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
