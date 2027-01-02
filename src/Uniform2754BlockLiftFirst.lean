import Uniform2754BlockLiftFinite
import Uniform2754BlockCut
namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
section
section
variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


abbrev Ranks := Fin 4 → ℕ
def atFirst (depart : X → ℕ) (i : Fin 4) (z : X) := decide (i.val ≤ depart z)
def silent (r : Run) (tag target : Ranks) (A : Finset (Fin 4)) :=
  ∀ i ∈ A, ¬ pays (r.atSlot i) (tag i) (target i)

variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))

def runs := Sum.elim (fun j => Run.initial (depart (x j))) arrive
def ranks := Sum.elim (fun j => tag (x j)) aux

theorem counts (h : ∀ j, activation (arrive j)) (i : Fin 4) :
    (old (runs depart x arrive) i).card = (following (atFirst depart i) x).card ∧
    (fresh (runs depart x arrive)).card = Fintype.card J := by
  have neg (j) : ¬original i (arrive j) := by
    have a := h j
    cases e : arrive j <;> rw [e] at a <;> simp_all [activation,original]
  simp only [old,fresh,following,card_eq_sum_ones,sum_filter,Fintype.sum_sum_type]
  have a0 (j : ℕ) : ¬activation (.initial j) := by simp [activation]
  have o0 (j : ℕ) : original i (.initial j) ↔ i.val ≤ j := Iff.rfl
  simp only [runs,Sum.elim_inl,Sum.elim_inr,o0,a0,neg,h,atFirst,decide_eq_true_eq,
    if_neg,if_true,if_false,sum_const_zero,add_zero,zero_add]
  simp

theorem exact_split :
    noHitExact (runs depart x arrive) (ranks tag x aux) target A ↔
      (∀ j, silent (.initial (depart (x j))) (tag (x j)) target A) ∧
      (∀ j, silent (arrive j) (aux j) target A) := by
  constructor
  · exact fun e => ⟨fun j i m hit => e i m ⟨.inl j,hit⟩, fun j i m hit => e i m ⟨.inr j,hit⟩⟩
  rintro ⟨l,r⟩ i m ⟨j,h⟩
  cases j with
  | inl j => exact l j i m h
  | inr j => exact r j i m h

theorem cut_split (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    noHitCut (runs depart x arrive) (ranks tag x aux) target A ↔
      ((∀ j, silent (.initial (depart (x j))) (tag (x j)) target A) ∧
       (∀ j, silent (arrive j) (aux j) target A)) ∧
      (following (atFirst depart (A.min' ne)) x).card + Fintype.card J < 8 := by
  rw [earliest _ _ _ _ ne,exact_split,(counts depart x arrive h _).1,(counts depart x arrive h (A.min' ne)).2]
#print axioms cut_split

end

variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))

variable (z : R) (w : X → R) (u : R)

def one (v : X) :=
  if silent (.initial (depart v)) (tag v) target A then
    w v * z ^ ((Run.initial (depart v)).atom 2).stay else 0
def rest :=
  if ∀ j, silent (arrive j) (aux j) target A then u * z ^ survivors arrive else 0
def testRow :=
  if noHitCut (runs depart x arrive) (ranks tag x aux) target A then
    (∏ j, w (x j)) * u * z ^ survivors (runs depart x arrive) else 0

theorem survivors_sum :
    survivors (runs depart x arrive) =
      (∑ j, ((Run.initial (depart (x j))).atom 2).stay) + survivors arrive := by
  rw [survivors,Fintype.sum_sum_type]
  rfl
theorem one_product :
    (∏ j, one depart tag target A z w (x j)) =
      if ∀ j, silent (.initial (depart (x j))) (tag (x j)) target A then
        (∏ j, w (x j)) * z ^ (∑ j, ((Run.initial (depart (x j))).atom 2).stay) else 0 := by
  split
  · rename_i e
    simp only [one,e,if_true,prod_mul_distrib,prod_pow_eq_pow_sum]
  · rename_i e
    push Not at e
    obtain ⟨j,h⟩ := e
    exact prod_eq_zero (mem_univ j) (by simp [one,h])
theorem row_as_product (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    testRow depart tag x arrive aux target A z w u =
      (if (following (atFirst depart (A.min' ne)) x).card + Fintype.card J < 8
        then ∏ j, one depart tag target A z w (x j) else 0) * rest arrive aux target A z u := by
  rw [testRow,one_product,rest,survivors_sum,pow_add]
  simp only [cut_split depart tag x arrive aux target A h ne]
  split_ifs <;> first | ac_rfl | simp_all
#print axioms row_as_product

end

variable {I J X R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [CommSemiring R]


variable (depart : X → ℕ) (tag : X → Ranks) (x : I → X)
    (arrive : J → Run) (aux : J → Ranks) (target : Ranks) (A : Finset (Fin 4))

variable (z : R) (w : X → R) (u : R)

def early (i : Fin 4) := ∑ v, if depart v < i.val then w v else 0
theorem silent_early (v : X) (ne : A.Nonempty) (lt : depart v < (A.min' ne).val) :
    silent (.initial (depart v)) (tag v) target A ∧
    ((Run.initial (depart v)).atom 2).stay = 0 := by
  constructor
  · intro i e
    have s : (A.min' ne).val ≤ i.val := A.min'_le _ e
    simp [Run.atSlot,show ¬ i.val < depart v by omega,show i.val ≠ depart v by omega,
      pays,automatic,compares]
  · have hi := (A.min' ne).isLt
    simp [Run.atom,Run.streak,show depart v ≠ 4 by omega]
theorem early_mass (ne : A.Nonempty) :
    mass (atFirst depart (A.min' ne)) (one depart tag target A z w) false =
      early depart w (A.min' ne) := by
  unfold mass early
  apply sum_congr rfl
  intro v _
  by_cases e : depart v < (A.min' ne).val
  · obtain ⟨a,b⟩ := silent_early depart tag target A v ne e
    simp [atFirst,not_le.mpr e,one,e,a,b]
  simp [atFirst,le_of_not_gt e,e]
theorem run_lift (I : Type) [Fintype I] [DecidableEq I]
    (h : ∀ j, activation (arrive j)) (ne : A.Nonempty) :
    (∑ x : I → X, testRow depart tag x arrive aux target A z w u) =
      kept 8 (Fintype.card I) (Fintype.card J) (early depart w (A.min' ne))
        (mass (atFirst depart (A.min' ne)) (one depart tag target A z w) true)
        (rest arrive aux target A z u) := by
  simp_rw [row_as_product depart tag _ arrive aux target A z w u h ne]
  rw [←sum_mul,finite_lift,early_mass _ _ _ _ _ _ ne]
#print axioms run_lift

theorem unconditioned (I : Type) [Fintype I] [DecidableEq I] :
    (∑ x : I → X, testRow depart tag x arrive aux target ∅ z w u) =
      (∑ v, w v * z ^ ((Run.initial (depart v)).atom 2).stay) ^ Fintype.card I *
      (u * z ^ survivors arrive) := by
  let f := fun (_ : I) (v : X) => w v * z ^ ((Run.initial (depart v)).atom 2).stay
  have p : (∏ i : I, ∑ v, f i v) =
      (∑ v, w v * z ^ ((Run.initial (depart v)).atom 2).stay) ^ Fintype.card I := by
    simp [f]
  rw [←p,Fintype.prod_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [testRow,if_pos (BlockCut.empty (runs depart x arrive) (ranks tag x aux) target),survivors_sum,pow_add]
  simp only [f,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [mul_mul_mul_comm]
#print axioms unconditioned

end
end Alias29.U2754.BlockLift
