import Uniform2752Trees
import Alias29PortPairStop

/-! Honest lazy calls on the public lower-tree shapes. Every join has both
lists of the stated length. No distributional assumptions are needed
for the demand and cost bounds on such a tape. -/

namespace Uniform2752.TreeCost
open Uniform2752.Trees ShrincsGolfCandidate.Match
open Finset
set_option autoImplicit false

/-- Two length-n input lists for the alternating scan. -/
abbrev Lists (m n : ℕ) :=
  (Fin ((n+n+1)/2) → Fin m) × (Fin ((n+n)/2) → Fin m)

/-- At each join, supply both lists of labels and the two child tapes.
This presumes availability. It imposes no independence requirement. -/
def Tape : Shape → Type
  | .leaf _ => Unit
  | .join m n _ a b => Lists m n × Tape a × Tape b

/-- The local charge is one call per entry read. Left supplies the first
entry. Recursively charge the children for the prefixes read. -/
def calls : (p : Shape) → ℕ → Tape p → ℕ
  | .leaf _, _, _ => 0
  | .join _ n _ a b, t, x =>
    let s := Pair.used (n+n) t x.1
    s + calls a ((s+1)/2) x.2.1 + calls b (s/2) x.2.2

/-- A subtree that receives no demand contributes no calls. -/
theorem calls_zero (p : Shape) (x : Tape p) : calls p 0 x = 0 := by
  induction p with
  | leaf => rfl
  | join m n cap a b left right =>
    rw [calls]
    simp [Pair.used, left, right]

/-- At modulus one every pair matches. -/
def fullReads (n t : ℕ) :=
  #{s ∈ range (n+n) | ((s+1)/2) * (s/2) < t}

theorem used_one (n t : ℕ) (p : Lists 1 n) :
    Pair.used (n+n) t p = fullReads n t := by
  unfold Pair.used fullReads
  congr 1
  refine filter_congr fun s hs => ?_
  have h := mem_range.mp hs
  rw [Pair.cntP_eq (by omega) (by omega)]
  simp [cnt, show ∀ x y : Fin 1, (x = y) ↔ True from
    fun _ _ => iff_true_intro (Subsingleton.elim _ _)]

/-- Use the exact stopping time at full joins. At a charged join,
a positive request is charged at most n+n reads, including exhaustion. -/
def limit (m n t : ℕ) : ℕ :=
  if m = 1 then fullReads n t else if t = 0 then 0 else n+n

def bound : Shape → ℕ → ℕ
  | .leaf _, _ => 0
  | .join m n _ a b, t =>
    let s := limit m n t
    s + bound a ((s+1)/2) + bound b (s/2)

private theorem used_le {m n u t : ℕ} (p : Lists m n) (hut : u ≤ t) :
    Pair.used (n+n) u p ≤ limit m n t := by
  by_cases h : m = 1
  · subst m
    rw [used_one, limit, if_pos rfl]
    exact card_le_card fun _ hs => mem_filter.mpr
      ⟨(mem_filter.mp hs).1, lt_of_lt_of_le (mem_filter.mp hs).2 hut⟩
  rw [limit, if_neg h]
  split_ifs with ht
  · simp [Pair.used, show u = 0 by omega]
  · exact (card_filter_le _ _).trans (by simp)

theorem calls_le (p : Shape) {u t : ℕ} (hut : u ≤ t) (x : Tape p) :
    calls p u x ≤ bound p t := by
  induction p generalizing u t with
  | leaf => exact le_rfl
  | join m n cap a b left right =>
    have hs := used_le (m := m) (n := n) x.1 hut
    exact Nat.add_le_add (Nat.add_le_add hs
      (left (Nat.div_le_div_right (Nat.add_le_add_right hs 1)) x.2.1))
      (right (Nat.div_le_div_right hs) x.2.2)

def allFull : Shape → Prop
  | .leaf _ => True
  | .join m _ _ a b => m = 1 ∧ allFull a ∧ allFull b

theorem calls_eq {p : Shape} (h : allFull p) (t : ℕ) (x : Tape p) :
    calls p t x = bound p t := by
  induction p generalizing t with
  | leaf => rfl
  | join m n cap a b left right =>
    obtain ⟨rfl, hl, hr⟩ := h
    rw [calls, bound, limit, if_pos rfl, used_one, left hl, right hr]

/-- Left-to-right order at a chosen depth. -/
def cut : ℕ → Shape → List Shape
  | 0, p => [p]
  | _+1, .leaf _ => []
  | d+1, .join _ _ _ a b => cut d a ++ cut d b

structure Request where
  shape : Shape
  demand : ℕ
  tape : Tape shape

def Request.cost (r : Request) := calls r.shape r.demand r.tape

/-- Include zero demands so that positions are independent of the tape. -/
def requests : ℕ → (p : Shape) → ℕ → Tape p → List Request
  | 0, p, t, x => [⟨p, t, x⟩]
  | _+1, .leaf _, _, _ => []
  | d+1, .join _ n _ a b, t, x =>
    let s := Pair.used (n+n) t x.1
    requests d a ((s+1)/2) x.2.1 ++ requests d b (s/2) x.2.2

/-- Each demand lies within the width of the corresponding subtree. -/
theorem within (d : ℕ) (p : Shape) (hp : p.valid = true) {t : ℕ} (ht : t ≤ p.out)
    (x : Tape p) : List.Forall₂ (fun r q => r.shape = q ∧ r.demand ≤ q.out)
      (requests d p t x) (cut d p) := by
  induction d generalizing p t with
  | zero => exact .cons ⟨rfl, ht⟩ .nil
  | succ d ih =>
    cases p with
    | leaf => exact .nil
    | join m n cap a b =>
      simp only [Shape.valid, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨⟨⟨⟨⟨_, ha⟩, hb⟩, _⟩, _⟩, va⟩, vb⟩ := hp
      let s := Pair.used (n+n) t x.1
      have hs : s ≤ n+n := (card_filter_le _ _).trans (by simp)
      exact List.rel_append (ih a va (t := (s+1)/2) (by omega) x.2.1)
        (ih b vb (t := s/2) (by omega) x.2.2)

/-- Charge only the joins strictly above the cut. -/
def overhead : ℕ → (p : Shape) → ℕ → Tape p → ℕ
  | 0, _, _, _ => 0
  | _+1, .leaf _, _, _ => 0
  | d+1, .join _ n _ a b, t, x =>
    let s := Pair.used (n+n) t x.1
    s + overhead d a ((s+1)/2) x.2.1 + overhead d b (s/2) x.2.2

/-- Replace all subtrees at a cut by their requested costs exactly once. -/
theorem split (d : ℕ) (p : Shape) (t : ℕ) (x : Tape p) :
    calls p t x = overhead d p t x + ((requests d p t x).map Request.cost).sum := by
  induction d generalizing p t with
  | zero => simp [overhead, requests, Request.cost]
  | succ d ih =>
    cases p with
    | leaf => rfl
    | join m n cap a b =>
      rw [calls, overhead, requests, List.map_append, List.sum_append, ih a, ih b]
      omega

namespace HT1

def base := full (.leaf 3) 9
def short := full base 81
def ordinary := level (full base 69) 16 81
def atSix (p : Shape) := level p 17 140
def atFive (p : Shape) := level (atSix p) 32 344
def atFour (p : Shape) := level (atFive p) 131 627

/-- The first mixed join is the last position at depth 3. Its left
child is ordinary, its right child is the short subtree. -/
theorem mixed : cut 3 ht1 =
    List.replicate 7 (level (atFour ordinary) 256 1185) ++
      [level (atFour ordinary) 256 1185 (atFour short)] := by rfl

/-- At depths 4 through 7 the short positions form the final sixteenth
in left-to-right order. These equalities check the full subtrees. -/
theorem positions :
    cut 4 ht1 = List.replicate 15 (atFour ordinary) ++ [atFour short] ∧
    cut 5 ht1 = List.replicate 30 (atFive ordinary) ++ List.replicate 2 (atFive short) ∧
    cut 6 ht1 = List.replicate 60 (atSix ordinary) ++ List.replicate 4 (atSix short) ∧
    cut 7 ht1 = List.replicate 120 ordinary ++ List.replicate 8 short :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem demands (d : ℕ) {t : ℕ} (ht : t ≤ (JoinTails.widths 1).get 0)
    (x : Tape ht1) : List.Forall₂ (fun r q => r.shape = q ∧ r.demand ≤ q.out)
      (requests d ht1 t x) (cut d ht1) :=
  within d ht1 (valid_ht 1) (ht.trans_eq (out_ht 1).symm) x

/-- Each short child needs both of its nine-entry lists at full
demand. Every call here occurs at modulus one. -/
theorem short_exact (t : ℕ) (x : Tape short) :
    calls short t x = bound short t :=
  calls_eq (p := short) ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩ t x

/-- The modulus-17 scan over two short children needs only the parent
labels to determine its cost. -/
theorem short_parent (t : ℕ) (x : Tape (atSix short)) :
    calls (atSix short) t x =
      let s := Pair.used 162 t x.1
      s + bound short ((s+1)/2) + bound short (s/2) := by
  let s := Pair.used 162 t x.1
  change s + calls short ((s+1)/2) x.2.1 + calls short (s/2) x.2.2 = _
  rw [short_exact, short_exact]

/-- Deterministic caps per position. Each parent already includes
both children. -/
theorem limits :
    bound short 81 = 30 ∧ bound ordinary 81 = 196 ∧
    bound (atSix short) 140 = 222 ∧ bound (atSix ordinary) 140 = 554 ∧
    bound (atFive short) 344 = 724 ∧ bound (atFive ordinary) 344 = 1388 ∧
    bound (atFour short) 627 = 2136 ∧ bound (atFour ordinary) 627 = 3464 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem root_limit : bound ht1 ((JoinTails.widths 1).get 0) = 101280 := by
  decide +kernel

theorem total {t : ℕ} (ht : t ≤ (JoinTails.widths 1).get 0) (x : Tape ht1) :
    calls ht1 t x ≤ 101280 := (calls_le ht1 ht x).trans_eq root_limit

end HT1

#print axioms calls_zero
#print axioms used_one
#print axioms calls_le
#print axioms calls_eq
#print axioms within
#print axioms split
#print axioms HT1.mixed
#print axioms HT1.positions
#print axioms HT1.demands
#print axioms HT1.short_exact
#print axioms HT1.short_parent
#print axioms HT1.limits
#print axioms HT1.root_limit
#print axioms HT1.total
end Uniform2752.TreeCost
