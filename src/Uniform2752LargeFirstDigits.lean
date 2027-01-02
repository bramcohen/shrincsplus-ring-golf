import Uniform2752LargeFirstMasks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Rank


structure Run where
  miss : Miss
  carry : Bool
  mult : ℕ

def coeff (r : List Run) (D : Miss) (b : Bool) : ℕ :=
  (r.map fun x => if D ⊆ x.miss ∧ x.carry = b then x.mult else 0).sum

def times (row : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ
  | 0 => a * row 0
  | h+1 => a * row (h+1) + b * row h

def layer (r : List Run) (D : Miss) (row : ℕ → ℕ) :=
  times row (coeff r D false) (coeff r D true)

def admissible (D : Miss) (h : ℕ) (x : Run) (row : ℕ → ℕ) :=
  if D ⊆ x.miss ∧ x.carry.toNat ≤ h then x.mult * row (h - x.carry.toNat) else 0

theorem layer_sum (r : List Run) (D : Miss) (row : ℕ → ℕ) (h : ℕ) :
    layer r D row h = (r.map fun x => admissible D h x row).sum := by
  induction r with
  | nil => cases h <;> simp [layer,times,coeff]
  | cons x r ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    rcases x with ⟨E,b,m⟩
    cases b <;> cases h <;> by_cases g : D ⊆ E <;>
      simp [layer,times,coeff,admissible,g,add_mul] <;> ring


structure Outcome where
  miss : Miss
  count : ℕ
  mult : ℕ

def attach (x : Run) (y : Outcome) : Outcome :=
  ⟨x.miss ∩ y.miss,x.carry.toNat+y.count,x.mult*y.mult⟩

def outcomes : List (List Run) → List Outcome
  | [] => [⟨univ,0,1⟩]
  | r :: rs => r.flatMap fun x => (outcomes rs).map (attach x)

def tally (D : Miss) (h : ℕ) (y : Outcome) :=
  if D ⊆ y.miss ∧ y.count = h then y.mult else 0

def row (D : Miss) : List (List Run) → ℕ → ℕ
  | [] => fun h => if h = 0 then 1 else 0
  | r :: rs => layer r D (row D rs)

theorem attach_tally (x : Run) (D : Miss) (h : ℕ) (ys : List Outcome) :
    admissible D h x (fun u => (ys.map (tally D u)).sum) =
      ((ys.map (attach x)).map (tally D h)).sum := by
  induction ys with
  | nil => simp [admissible]
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    by_cases g : D ⊆ x.miss ∧ x.carry.toNat ≤ h
    · have e : x.carry.toNat + y.count = h ↔ y.count = h - x.carry.toNat := by omega
      simp [admissible,g,tally,attach,subset_inter_iff,e,mul_add,mul_ite]
    · have e : ¬ ((D ⊆ x.miss ∧ D ⊆ y.miss) ∧ x.carry.toNat + y.count = h) :=
        fun w => g ⟨w.1.1,by omega⟩
      simp only [admissible,if_neg g,tally,attach,subset_inter_iff,if_neg e,zero_add]

theorem row_sum (D : Miss) (rs : List (List Run)) (h : ℕ) :
    row D rs h = ((outcomes rs).map (tally D h)).sum := by
  induction rs generalizing h with
  | nil => simp [row,outcomes,tally,eq_comm]
  | cons r rs ih =>
    rw [row,layer_sum,show row D rs = _ from funext ih,outcomes]
    induction r with
    | nil => simp
    | cons x r ind =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        List.sum_append]
      rw [ind,attach_tally]

theorem indexed (ys : List Outcome) (f : Outcome → ℕ) :
    (ys.map f).sum = ∑ i : Fin ys.length, f (ys.get i) := by
  rw [← List.sum_ofFn]
  change _ = (List.ofFn (f ∘ ys.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

def massAt (ys : List Outcome) (h : ℕ) (i : Fin ys.length) :=
  if (ys.get i).count = h then (ys.get i).mult else 0

theorem row_inclusive (D : Miss) (rs : List (List Run)) (h : ℕ) :
    row D rs h = Masks.inclusive univ (fun i => ((outcomes rs).get i).miss)
      (massAt (outcomes rs) h) D := by
  rw [row_sum,indexed]
  refine sum_congr rfl fun i _ => ?_
  simp only [tally,massAt,ite_and]


/-- Mix target words before rounding, keeping one fixed target for every run. -/
structure Target where
  mult : ℕ
  runs : List (List Run)

def scaled (a : ℕ) (y : Outcome) : Outcome := {y with mult := a*y.mult}

def population (ts : List Target) :=
  ts.flatMap fun t => (outcomes t.runs).map (scaled t.mult)

def aggregate (ts : List Target) (D : Miss) (h : ℕ) :=
  (ts.map fun t => t.mult * row D t.runs h).sum

theorem scaled_sum (a : ℕ) (D : Miss) (h : ℕ) (ys : List Outcome) :
    a * (ys.map (tally D h)).sum = ((ys.map (scaled a)).map (tally D h)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,ih]
    simp [tally,scaled,mul_ite]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem target_sum (ts : List Target) (D : Miss) (h : ℕ) :
    aggregate ts D h = ((population ts).map (tally D h)).sum := by
  unfold aggregate population
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,ih]
    rw [row_sum,scaled_sum]

theorem target_inclusive (ts : List Target) (D : Miss) (h : ℕ) :
    aggregate ts D h = Masks.inclusive univ (fun i => ((population ts).get i).miss)
      (massAt (population ts) h) D := by
  rw [target_sum,indexed]
  refine sum_congr rfl fun i _ => ?_
  simp only [tally,massAt,ite_and]

def exactTable (ts : List Target) (h : ℕ) :=
  Masks.unpack (fun D => aggregate ts D h) [0,1,2,3]

theorem table_eq (ts : List Target) (h : ℕ) :
    exactTable ts h = Masks.unpack
      (Masks.inclusive univ (fun i => ((population ts).get i).miss) (massAt (population ts) h))
      [0,1,2,3] := by
  unfold exactTable
  rw [funext (fun D => target_inclusive ts D h)]

theorem row_payment (ts : List Target) (L : Law) (f : Option (Fin 4))
    (i h : FirstState) (m : Fin 15) (ok : L.feasible f i h m)
    (counts : L.count f i.1 h.1 (m.val-must f) = exactTable ts h.1.val)
    (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    (((L.price i.2 - i.1.val).descFactorial (m.val-must f) : ℕ) : ℚ) *
      ((∑ x, (massAt (population ts) h.1.val x : ℚ) * p ((population ts).get x).miss) /
        denominator L.words i.1.val m.val f) ≤
      ∑ D : Miss, L.pay f i h m D * p D :=
  Masks.payment univ (fun x => ((population ts).get x).miss) (massAt (population ts) h.1.val)
    L f i h m ok (counts.trans (table_eq ..)) p hp

abbrev Digits := Fin 4 → Fin 16

structure Letter where
  digits : Digits
  mult : ℕ

def stops (r : ℕ) (target helper : Digits) (d : Fin 4) : Run where
  miss := univ.filter fun i =>
    i.val < r ∨ d.val < i.val ∨ (i.val < d.val ∧ helper i < target i)
  carry := false
  mult := 8 / 2^(d.val-r)

def stays (r : ℕ) (target helper : Digits) : Run where
  miss := univ.filter fun i => i.val < r ∨ helper i < target i
  carry := true
  mult := 2^r

def branch (r : ℕ) (t : Digits) (y : Letter) : List Run :=
  let res := stays r t y.digits ::
    ((List.finRange 4).filter fun d => r ≤ d.val).map (stops r t y.digits)
  res.map fun x => {x with mult := y.mult*x.mult}

def helpers (words : List Letter) (t : Digits) (r : ℕ) :=
  words.flatMap (branch r t)

def blocks (words : List Letter) (support : Miss) (forced : Option (Fin 4))
    (c m : ℕ) (t : Letter) : Target where
  mult := t.mult
  runs := List.replicate c (helpers words t.digits 0) ++
    List.replicate m (support.toList.flatMap fun a => helpers words t.digits (a.val+1)) ++
    forced.toList.map (fun a => helpers words t.digits (a.val+1))

def makeLaw (words : List Letter) (hn : 0 < (words.map Letter.mult).sum) (support : Miss)
    (price : Fin 8 → ℕ) : Law where
  words := (words.map Letter.mult).sum
  positive := hn
  price := price
  support := support
  count f c h m := exactTable (words.map (blocks words support f c.val m)) h.val

theorem stop_test (r : ℕ) (t y : Digits) (d : Fin 4) (D : Miss) (hd : r ≤ d.val) :
    D ⊆ (stops r t y d).miss ↔
    d ∉ D ∧ ∀ i ∈ D, r ≤ i.val → i.val < d.val → y i < t i := by
  simp only [stops,subset_iff,mem_filter,mem_univ,true_and]
  constructor
  · intro g
    refine ⟨fun h => ?_,fun i hi hr hi' => ?_⟩
    · have := g h
      omega
    · have := g hi
      omega
  · rintro ⟨hd',g⟩ i hi
    have ne : i ≠ d := by rintro rfl; contradiction
    have := g i hi
    omega

theorem stay_test (r : ℕ) (t y : Digits) (D : Miss) :
    D ⊆ (stays r t y).miss ↔ ∀ i ∈ D, r ≤ i.val → y i < t i := by
  simp only [stays,subset_iff,mem_filter,mem_univ,true_and]
  exact ⟨fun g i hi h => (g hi).resolve_left (by omega), fun g i hi =>
    (lt_or_ge i.val r).imp_right (g i hi)⟩

theorem branch_mass (r : ℕ) (hr : r ≤ 4) (t : Digits) (y : Letter) :
    ((branch r t y).map Run.mult).sum = y.mult * 16 := by
  have split : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have fr : List.finRange 4 = [0,1,2,3] := by decide
  rcases split with rfl|rfl|rfl|rfl|rfl <;>
    simp [branch,fr,stays,stops] <;> ring

theorem helpers_mass (words : List Letter) (r : ℕ) (hr : r ≤ 4) (t : Digits) :
    ((helpers words t r).map Run.mult).sum = 16 * (words.map Letter.mult).sum := by
  unfold helpers
  induction words with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,branch_mass _ hr,ih,
      List.map_cons,List.sum_cons,mul_add,mul_comm y.mult]

end Rank
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
