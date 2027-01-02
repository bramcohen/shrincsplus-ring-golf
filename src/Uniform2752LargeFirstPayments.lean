import Uniform2752LargeFirstMix
import Uniform2752LargeFirstSlots
import Uniform2752LargeFirstLaw
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.List.FinRange
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

namespace Slots

def single (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15)
    (a : Fin 4) (forced : Bool) :=
  ∑ D : Miss, if pass j z D i h then
    if forced then s.law.pay (some a) i h m D * s.weight D
    else s.law.pay none i h m D * s.weight (D.erase a)
  else 0

theorem decompose (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    (s.modified j z).pay i h m =
      ∑ a, (s.free a * s.single j z i h m a false +
        s.force a * s.single j z i h m a true) := by
  simp only [modified,single,mul_sum,← sum_add_distrib,Bool.false_eq_true,if_false,if_true]
  rw [sum_comm (s := (univ : Finset (Fin 4)))]
  refine sum_congr rfl fun D _ => ?_
  by_cases hD : pass j z D i h
  · simp only [if_pos hD,freeWeight,mul_sum,sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      ring
    · refine sum_subset (subset_univ _) fun a _ ha => ?_
      have bad : ¬ s.law.feasible (some a) i h m := fun f => ha (f.2.2.1 a rfl)
      simp [Law.pay,bad]
  · simp [hD]

end Slots

structure Rates where
  law : Fin 11 → Law
  price : ℕ → ℚ
  nonneg : ∀ t, 0 ≤ price t
  guard : Bool → Fin 34 → ℚ

namespace Rates

def slots (r : Rates) (v : Front) (j : ℕ) (z : Fin 11) : Slots where
  law := r.law z
  cost a := r.price (Front.slot z a)
  free a := v.free j (Front.slot z a)
  force a := v.force j (Front.slot z a)
  cost0 _ := r.nonneg _
  free0 _ := v.free0 ..
  force0 _ := v.force0 ..

def inputs (r : Rates) (v : Front) (j : ℕ) :=
  inputsOf j (r.slots v j) v.normal v.normal0 r.guard

theorem retained (r : Rates) (v : Front) (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    ((r.inputs v j).changeAt j z).pay i h m =
      ((r.slots v j z).modified j z).pay i h m := by
  rw [Inputs.changeAt]
  split
  · next hz =>
    have pre (a : Fin 4) := v.outside j (Front.slot z a) (Or.inl (by unfold Front.slot; omega))
    rw [Slots.decompose]
    exact (sum_eq_zero fun a _ => by simp [slots,(pre a).1,(pre a).2]).symm
  · rfl

end Rates
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false

namespace Masks

/-- Remove one bit of ambiguity from the table of inclusive counts. -/
def unpack (raw : Miss → ℕ) : List (Fin 4) → Miss → ℕ
  | [], D => raw D
  | i :: is, D => if i ∈ D then unpack raw is D
    else unpack raw is D - unpack raw is (insert i D)

variable {X : Type} (samples : Finset X) (miss : X → Miss) (weight : X → ℕ)

def inclusive (D : Miss) :=
  ∑ x ∈ samples, if D ⊆ miss x then weight x else 0

def agrees (D E : Miss) (is : List (Fin 4)) : Prop :=
  D ⊆ E ∧ ∀ i ∈ is, i ∈ E → i ∈ D

theorem partial_count (is : List (Fin 4)) (nd : is.Nodup) (D : Miss) :
    unpack (inclusive samples miss weight) is D =
    ∑ x ∈ samples, if agrees D (miss x) is then weight x else 0 := by
  induction is generalizing D with
  | nil => simp [unpack,inclusive,agrees]
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    rw [unpack,ih hn]
    split
    · next hd =>
      refine sum_congr rfl fun x _ => ?_
      simp [agrees,hd]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · next hd =>
      rw [ih hn]
      refine Nat.sub_eq_of_eq_add ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have ins : agrees (insert i D) (miss x) is ↔ i ∈ miss x ∧ agrees D (miss x) is := by
        simp only [agrees,insert_subset_iff]
        refine ⟨fun h => ⟨h.1.1,h.1.2,?_⟩,fun h => ⟨⟨h.1,h.2.1⟩,?_⟩⟩
        · intro a ha hx
          exact (mem_insert.mp (h.2 a ha hx)).resolve_left (by rintro rfl; contradiction)
        · exact fun a ha hx => mem_insert_of_mem (h.2.2 a ha hx)
      rw [ins]
      by_cases hx : i ∈ miss x <;> simp [agrees,hx,hd] <;>
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem exact_count (D : Miss) :
    unpack (inclusive samples miss weight) [0,1,2,3] D =
      ∑ x ∈ samples, if miss x = D then weight x else 0 := by
  rw [partial_count _ _ _ _ (by decide)]
  refine sum_congr rfl fun x _ => ?_
  have all (i : Fin 4) : i ∈ [0,1,2,3] := by fin_cases i <;> decide
  have eq : agrees D (miss x) [0,1,2,3] ↔ miss x = D := by
    exact ⟨fun h => Subset.antisymm (fun i hi => h.2 i (all i) hi) h.1,
      fun h => by rw [h]; exact ⟨Subset.rfl,fun _ _ hi => hi⟩⟩
  rw [eq]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem charge (p : Miss → ℚ) :
    (∑ D : Miss, (unpack (inclusive samples miss weight) [0,1,2,3] D : ℚ) * p D) =
      ∑ x ∈ samples, (weight x : ℚ) * p (miss x) := by
  simp only [exact_count,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul]

theorem rounded (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) (d : ℕ) (hd : 0 < d) :
    (∑ x ∈ samples, (weight x : ℚ) * p (miss x)) / d ≤
      ∑ D : Miss, roundLaw (unpack (inclusive samples miss weight) [0,1,2,3] D) d * p D := by
  rw [← charge,sum_div]
  refine sum_le_sum fun D _ => ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (roundLaw_ge _ _ hd) (hp D)

theorem payment (L : Law) (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15)
    (ok : L.feasible f i h m)
    (counts : L.count f i.1 h.1 (m.val-must f) =
      unpack (inclusive samples miss weight) [0,1,2,3])
    (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    (((L.price i.2 - i.1.val).descFactorial (m.val-must f) : ℕ) : ℚ) *
      ((∑ x ∈ samples, (weight x : ℚ) * p (miss x)) /
        denominator L.words i.1.val m.val f) ≤
      ∑ D : Miss, L.pay f i h m D * p D := by
  have hd : 0 < denominator L.words i.1.val m.val f := by
    have hw := L.positive
    have hf := Nat.factorial_pos (m.val-must f)
    unfold denominator
    positivity
  simp only [Law.pay,if_pos ok,counts,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (rounded samples miss weight p hp _ hd) (by positivity)

end Masks
end
noncomputable section
open Finset
open scoped Classical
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

end Rank
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false

namespace Rank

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
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

namespace Rank

def targets (words : List Letter) (L : Law) (f : Option (Fin 4)) (i : FirstState)
    (m : Fin 15) := words.map (blocks words L.support f i.1.val (m.val-must f))

def bill (words : List Letter) (L : Law) (f : Option (Fin 4)) (i h : FirstState)
    (m : Fin 15) (p : Miss → ℚ) :=
  if L.feasible f i h m then
    let ys := population (targets words L f i m)
    (((L.price i.2 - i.1.val).descFactorial (m.val-must f) : ℕ) : ℚ) *
      ((∑ x, (massAt ys h.1.val x : ℚ) * p (ys.get x).miss) /
        denominator L.words i.1.val m.val f)
  else 0

def realized (words : List Letter) (L : Law) : Prop :=
  ∃ hn, L = makeLaw words hn L.support L.price

theorem bill_le {words : List Letter} {L : Law} (valid : realized words L)
    (f : Option (Fin 4)) (i h : FirstState) (m : Fin 15)
    (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    bill words L f i h m p ≤ ∑ D, L.pay f i h m D * p D := by
  unfold bill
  split
  · next ok =>
    apply row_payment _ _ _ _ _ _ ok _ p hp
    obtain ⟨hn,eq⟩ := valid
    rw [eq]
    rfl
  · next bad => simp [Law.pay,bad]

end Rank

namespace Slots

def toll (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState)
    (a : Option (Fin 4)) (D : Miss) :=
  if pass j z D i h then s.weight (a.elim D D.erase) else 0

theorem toll0 (s : Slots) (j : ℕ) (z : Fin 11) (i h : FirstState)
    (a : Option (Fin 4)) (D : Miss) : 0 ≤ s.toll j z i h a D := by
  unfold toll
  split
  · exact s.weight0 _
  · exact le_rfl

variable {s : Slots} {words : List Rank.Letter} (valid : Rank.realized words s.law)
include valid

theorem ordinary_le (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    Rank.bill words s.law none i h m (s.toll j z i h none) ≤
      (s.ordinary j z).pay i h m := by
  simpa only [toll,Option.elim,ordinary,mul_ite,mul_zero] using
    Rank.bill_le valid none i h m _ (s.toll0 j z i h none)

theorem modified_le (j : ℕ) (z : Fin 11) (i h : FirstState) (m : Fin 15) :
    (∑ a, (s.free a * Rank.bill words s.law none i h m (s.toll j z i h (some a)) +
      s.force a * Rank.bill words s.law (some a) i h m (s.toll j z i h none))) ≤
      (s.modified j z).pay i h m := by
  rw [decompose]
  refine sum_le_sum fun a _ => add_le_add (mul_le_mul_of_nonneg_left ?_ (s.free0 a))
    (mul_le_mul_of_nonneg_left ?_ (s.force0 a))
  · simpa only [toll,Option.elim,single,Bool.false_eq_true,if_false,mul_ite,mul_zero] using
      Rank.bill_le valid none i h m _ (s.toll0 j z i h (some a))
  · simpa only [toll,Option.elim,single,if_true,mul_ite,mul_zero] using
      Rank.bill_le valid (some a) i h m _ (s.toll0 j z i h none)

end Slots
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
