import Uniform2754HighSourceOrderedEventOrdEarlyGate
import Uniform2754HighSourceOrderedEventOrdEarlyFactors

/-! The unit-valued tables enforce flag and counter constraints.
An unflagged nonterminal may have active occurrences. An unflagged
terminal cannot have any. -/
namespace Uniform2754.EarlyReplay
open Table Digit
noncomputable section

structure Guard where
  scope : Scope
  accept : Env → Bool

namespace Guard

def factor (s : ℕ) (g : Guard) :=
  build (fun v => if g.accept v then s else 0) g.scope (fun _ => low)

def Holds (u : Env) (g : Guard) : Prop :=
  admissible u g.scope ∧
    ∀ w, (∀ j t, (j,t) ∈ g.scope → w j = u j) → g.accept w = true

theorem pays {u : Env} {g : Guard} (s : ℕ) (h : Holds u g) :
    read u (factor s g) = s := by
  unfold factor
  rw [compile_read _ _ _ _ h.1, if_pos (h.2 u (by simp))]
  intro w hw
  rw [if_pos (h.2 w hw), if_pos (h.2 u (by simp))]

theorem unit {u : Env} {gs : List Guard} {s : ℕ} (hs : 0 < s)
    (h : ∀ g ∈ gs, Holds u g) : normalized s u (gs.map (factor s)) = 1 := by
  induction gs with
  | nil => simp [normalized]
  | cons g gs ih =>
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold normalized at ht ⊢
    rw [List.map_cons,List.map_cons,List.prod_cons,pays s (h g (List.mem_cons_self ..)),
      div_self (by positivity),ht,one_mul]

def equal (l : Scope) (out : ℕ) (xs : List ℕ) : Guard :=
  ⟨l, fun u => bit u out == (xs.map (bit u)).sum⟩

def zero (l : Scope) (i : ℕ) : Guard :=
  ⟨l, fun u => bit u i == 0⟩

def legal (l : Scope) (flag : ℕ) (all banned : List ℕ) : Guard :=
  ⟨l, fun u => (bit u flag == 0) ||
    (((all.map (bit u)).sum == 1) && ((banned.map (bit u)).sum == 0))⟩

variable {l : Scope} {u : Env}

theorem bit_eq {w : Env} (hw : ∀ j t, (j,t) ∈ l → w j = u j)
    {i : ℕ} (hi : (i,false) ∈ l) : bit w i = bit u i := by
  simp only [bit,hw i false hi]

theorem bits_eq {w : Env} (hw : ∀ j t, (j,t) ∈ l → w j = u j)
    {xs : List ℕ} (hx : ∀ i ∈ xs, (i,false) ∈ l) : xs.map (bit w) = xs.map (bit u) :=
  List.map_congr_left fun i hi => bit_eq hw (hx i hi)

theorem holds_equal {i : ℕ} {xs : List ℕ} (ha : admissible u l) (hi : (i,false) ∈ l)
    (hx : ∀ j ∈ xs, (j,false) ∈ l) (he : bit u i = (xs.map (bit u)).sum) :
    Holds u (equal l i xs) := by
  refine ⟨ha, fun w hw => ?_⟩
  exact beq_iff_eq.mpr ((bit_eq hw hi).trans (he.trans (congrArg List.sum (bits_eq hw hx)).symm))

theorem holds_zero {i : ℕ} (ha : admissible u l) (hi : (i,false) ∈ l) (he : bit u i = 0) :
    Holds u (zero l i) :=
  ⟨ha,fun _ hw => beq_iff_eq.mpr ((bit_eq hw hi).trans he)⟩

theorem holds_legal {i : ℕ} {xs ys : List ℕ} (ha : admissible u l) (hi : (i,false) ∈ l)
    (hx : ∀ j ∈ xs, (j,false) ∈ l) (hy : ∀ j ∈ ys, (j,false) ∈ l)
    (he : bit u i ≠ 0 → (xs.map (bit u)).sum = 1 ∧ (ys.map (bit u)).sum = 0) :
    Holds u (legal l i xs ys) := by
  refine ⟨ha,fun w hw => ?_⟩
  by_cases h : bit u i = 0
  · simp [legal,bit_eq hw hi,h]
  simp [legal,bits_eq hw hx,bits_eq hw hy,(he h).1,(he h).2]

#print axioms unit
#print axioms holds_legal
end Guard
end
end Uniform2754.EarlyReplay
