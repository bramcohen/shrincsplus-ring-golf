import Uniform2754CallsScan
import Uniform2754CallsFull
import Uniform2754CallsDegrees

/-! Root offers, stopping at the first success, refusal limit, or exhaustion.
On the exceptional set the price is the deterministic cap. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

section
variable {I V : Type} (G A : V → Bool) (f : I → V)

/-- The first component bills every offer, including all refusals.
The second signals failure. -/
def walk : List I → ℕ → ℕ × Bool
  | [],_ => (0,true)
  | _::_,0 => (0,true)
  | a::as,k+1 =>
    if G (f a) then (1,false)
    else
      let p := walk as (if A (f a) then k else k+1)
      (p.1+1,p.2)

theorem walk_le (xs : List I) (k : ℕ) :
    (walk G A f xs k).1 ≤ tries G f xs ∧ tries G f xs ≤ xs.length := by
  induction xs generalizing k with
  | nil => simp [walk,tries]
  | cons a xs ih =>
    have h := (ih 0).2
    cases k with
    | zero => simp [walk,tries]; split <;> omega
    | succ k =>
      have := (ih (if A (f a) then k else k+1)).1
      simp only [walk,tries,List.length_cons]
      split <;> simp only <;> omega

theorem walk_hit (xs : List I) (k : ℕ) (h : (walk G A f xs k).2 = false) :
    ∃ x, (xs.take (walk G A f xs k).1).getLast? = some x ∧ G (f x) := by
  induction xs generalizing k with
  | nil => simp [walk] at h
  | cons a xs ih =>
    cases k with
    | zero => simp [walk] at h
    | succ k =>
      by_cases hg : G (f a) = true
      · exact ⟨a,by simp [walk,hg],hg⟩
      simp only [walk,hg,Bool.false_eq_true,↓reduceIte] at h ⊢
      obtain ⟨x,hx,g⟩ := ih _ h
      refine ⟨x,?_,g⟩
      rw [List.take_succ_cons]
      generalize xs.take _ = l at hx ⊢
      cases l with
      | nil => simp at hx
      | cons => simpa using hx
end

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2^b)) (G A : V → Bool) {w : Width}

def outcome (p : Tape N V w) :=
  walk G A p.2 (lst π res (shape w) p.1) 14

theorem count_le (p : Tape N V w) : (outcome π res G A p).1 ≤ 722181 := by
  obtain ⟨h,j⟩ := walk_le G A p.2 (lst π res (shape w) p.1) 14
  exact (h.trans (j.trans (lst_le ..))).trans (profile_eq w).2.1.le

def prefixVisit (p : Tape N V w) : Visit w where
  base := full _ (fixed_unique w)
  below := scanTrace π res w p.1 (outcome π res G A p).1
  offers := indices _ (count_le π res G A p)
  distinct := indices_once _ _
  replay := if (outcome π res G A p).2 then none else (indices _ (count_le π res G A p)).getLast?
  accepted := by intro i h; split at h <;> simp_all

theorem prefix_work (p : Tape N V w) :
    (prefixVisit π res G A p).work ≤ needed π res G p := by
  simp only [Visit.work,prefixVisit,scanTrace,indices_len,emitted,needed]
  have h := (walk_le G A p.2 (lst π res (shape w) p.1) 14).1
  rw [add_comm]
  exact Nat.add_le_add h (work_mono π res _ _ _ _ _ h)

def capVisit (w : Width) : Visit w where
  base := full _ (fixed_unique w)
  below := full _ (search_unique w)
  offers := indices _ le_rfl
  distinct := indices_once _ _
  replay := none
  accepted := by simp

theorem cap_work (w : Width) : (capVisit w).work = cost (search w) + 722181 := by
  simp only [Visit.work,capVisit,full_len,indices_len]

def billed (p : Expanded N V w) : Visit w :=
  if flawed π res p then capVisit w else prefixVisit π res G A p.1

def fails (p : Expanded N V w) : Bool :=
  decide (flawed π res p) || (outcome π res G A p.1).2

theorem billed_work (p : Expanded N V w) (h : ¬ flawed π res p) :
    (billed π res G A p).work ≤ needed π res G p.1 := by
  rw [billed,if_neg h]
  exact prefix_work ..

#print axioms walk_hit
#print axioms prefix_work
#print axioms billed_work
end
end Uniform2754.Calls
