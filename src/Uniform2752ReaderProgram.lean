import ShrincsGolf.Oracle
import Uniform2752ReaderSchedule

/-!
# The schedule of an ideal hash program (ReaderMixture §2, chain classes from a program)

An ideal signer routine is an `OracleComp HashSpec β` (for instance `Alias29.U2752.Top.leaves sk`).
Run against a fixed table `x`, it asks the queries `queryList x p` in order. Given a classifier
`cls : Query → Option ℕ`, the program is *ordered* when the classified queries it asks carry the
classes `0, 1, 2, …` in the order asked (`Ordered`); unclassified queries (coefficient and PRF
requests, say) may be interleaved freely.

* `queryList_cons`: the first query is fixed and the rest is the run of the continuation on the
  answer.
* `kth_agree`: if two tables agree on every unclassified cell and on every cell of class `< k`,
  and the program is ordered under both, then its `k`-th classified query is the same under both.
  The proof is induction on the program: a query before the `k`-th classified one is unclassified
  or of a smaller class, so both tables give it the same answer and the runs continue alike.
* `kth_cls`: under an ordered run with at least `k + 1` classified queries, the `k`-th one has class
  `k`.
* `Sched.ofProgram`: a program that is ordered with exactly `n` classified queries under every
  table is an adaptive schedule (`Uniform2752.Reader.Schedule.Sched`) whose true packet `tp k x` is
  its `k`-th classified query against `x`, and whose distinguished cell in class `k` is the true
  packet against the all-zero table. With `Sched.placed_tp`, after placement the physical answer
  at each true packet, computed from the physical table, is the normalized word at the
  distinguished cell.

Nothing here is specific to 2,752; the classifier and the program are supplied separately.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.Program
open ShrincsGolf OracleComp
open Uniform2752.Reader.Schedule

variable {β : Type}

/-- The queries a program asks, in order, when every query is answered from the table `x`. -/
def queryList (x : Query → BitVec 256) (p : OracleComp HashSpec β) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (x q)) p

@[simp] theorem queryList_pure (x : Query → BitVec 256) (b : β) : queryList x (pure b) = [] := rfl

theorem queryList_cons (x : Query → BitVec 256) (q : Query)
    (f : BitVec 256 → OracleComp HashSpec β) :
    queryList x (liftM (HashSpec.query q) >>= f) = q :: queryList x (f (x q)) := rfl

variable (cls : Query → Option ℕ)

/-- The classified queries of a list carry the classes `c, c + 1, …` in order. -/
def Ordered : ℕ → List Query → Prop
  | _, [] => True
  | c, q :: l => match cls q with
    | none => Ordered c l
    | some j => j = c ∧ Ordered (c + 1) l

/-- The classified queries of a list. -/
def classified (l : List Query) : List Query := l.filter fun q => (cls q).isSome

theorem classified_cons_none (q : Query) (l : List Query) (h : cls q = none) :
    classified cls (q :: l) = classified cls l := by
  simp [classified, h]

theorem classified_cons_some (q : Query) (l : List Query) (j : ℕ) (h : cls q = some j) :
    classified cls (q :: l) = q :: classified cls l := by
  simp [classified, h]

/-- In an ordered list from `c`, the `i`-th classified entry has class `c + i`. -/
theorem ordered_get : ∀ (l : List Query) (c i : ℕ) (q : Query), Ordered cls c l →
    (classified cls l)[i]? = some q → cls q = some (c + i)
  | [], _, _, _, _, h => by simp [classified] at h
  | r :: l, c, i, q, ho, h => by
    rcases hr : cls r with _ | j
    · rw [classified_cons_none cls r l hr] at h
      simp only [Ordered, hr] at ho
      exact ordered_get l c i q ho h
    · rw [classified_cons_some cls r l j hr] at h
      simp only [Ordered, hr] at ho
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        rw [← h, hr, ho.1, Nat.add_zero]
      · simp only [List.getElem?_cons_succ] at h
        rw [ordered_get l (c + 1) i q ho.2 h]
        congr 1; omega

/-- Two tables that agree on unclassified cells and on classes below `k` give the same `k`-th
classified query, when the program is ordered under both (counting from `c`). -/
theorem kth_agree (k : ℕ) (x x' : Query → BitVec 256)
    (hx : ∀ q, (∀ j, cls q = some j → j < k) → x q = x' q) :
    ∀ (p : OracleComp HashSpec β) (c : ℕ), Ordered cls c (queryList x p) →
      Ordered cls c (queryList x' p) →
      (classified cls (queryList x p)).take (k + 1 - c) =
        (classified cls (queryList x' p)).take (k + 1 - c) := by
  intro p
  induction p using OracleComp.inductionOn with
  | pure b => intro c _ _; rfl
  | query_bind q f ih =>
    intro c ho ho'
    rw [queryList_cons] at ho ho' ⊢
    rw [queryList_cons]
    rcases hq : cls q with _ | j
    · have e : x q = x' q := hx q fun j hj => by rw [hq] at hj; cases hj
      simp only [Ordered, hq] at ho ho'
      rw [classified_cons_none cls q _ hq, classified_cons_none cls q _ hq, ← e]
      rw [← e] at ho'
      exact ih (x q) c ho ho'
    · simp only [Ordered, hq] at ho ho'
      rw [classified_cons_some cls q _ j hq, classified_cons_some cls q _ j hq]
      rcases Nat.lt_or_ge c (k + 1) with hc | hc
      · rcases Nat.lt_or_ge c k with hck | hck
        · have e : x q = x' q := hx q fun j' hj' => by
            rw [hq] at hj'; cases hj'; omega
          rw [show k + 1 - c = (k + 1 - (c + 1)) + 1 by omega, List.take_succ_cons,
            List.take_succ_cons, ← e]
          rw [← e] at ho'
          rw [ih (x q) (c + 1) ho.2 ho'.2]
        · rw [show k + 1 - c = 0 + 1 by omega, List.take_succ_cons, List.take_succ_cons]
          simp
      · rw [show k + 1 - c = 0 by omega]
        simp

/-- The `k`-th classified query of a program against `x` (or `dflt`). -/
def kth (dflt : Query) (p : OracleComp HashSpec β) (k : ℕ) (x : Query → BitVec 256) : Query :=
  ((classified cls (queryList x p))[k]?).getD dflt

theorem kth_eq_of_agree (dflt : Query) (p : OracleComp HashSpec β) (k : ℕ)
    (x x' : Query → BitVec 256) (ho : Ordered cls 0 (queryList x p))
    (ho' : Ordered cls 0 (queryList x' p))
    (hx : ∀ q, (∀ j, cls q = some j → j < k) → x q = x' q) :
    kth cls dflt p k x = kth cls dflt p k x' := by
  have t := kth_agree cls k x x' hx p 0 ho ho'
  unfold kth
  rw [show k + 1 - 0 = k + 1 by omega] at t
  have a := congrArg (fun l : List Query => l[k]?) t
  simp only [List.getElem?_take, show k < k + 1 by omega, if_true] at a
  rw [a]

theorem kth_cls (dflt : Query) (p : OracleComp HashSpec β) (k : ℕ) (x : Query → BitVec 256)
    (ho : Ordered cls 0 (queryList x p)) (hk : k < (classified cls (queryList x p)).length) :
    cls (kth cls dflt p k x) = some k := by
  unfold kth
  rw [List.getElem?_eq_getElem hk, Option.getD_some]
  have := ordered_get cls _ 0 k _ ho (List.getElem?_eq_getElem hk)
  rw [this, Nat.zero_add]

/-- A program ordered with `n` classified queries under every table is an adaptive schedule. -/
def ofProgram [DecidableEq Query] (dflt : Query) (p : OracleComp HashSpec β) (n : ℕ)
    (hord : ∀ x, Ordered cls 0 (queryList x p))
    (hlen : ∀ x, (classified cls (queryList x p)).length = n) : Sched Query (BitVec 256) where
  n := n
  cls := cls
  d0 k := kth cls dflt p k fun _ => 0
  hd0 k hk := kth_cls cls dflt p k _ (hord _) (by rw [hlen]; exact hk)
  tp := kth cls dflt p
  htp k hk x := kth_cls cls dflt p k x (hord x) (by rw [hlen]; exact hk)
  reads k _ x x' hx := kth_eq_of_agree cls dflt p k x x' (hord x) (hord x') hx

theorem ofProgram_tp [DecidableEq Query] (dflt : Query) (p : OracleComp HashSpec β) (n : ℕ)
    (hord : ∀ x, Ordered cls 0 (queryList x p))
    (hlen : ∀ x, (classified cls (queryList x p)).length = n) (k : ℕ) (x : Query → BitVec 256) :
    (ofProgram cls dflt p n hord hlen).tp k x = kth cls dflt p k x := rfl

#print axioms kth_agree
#print axioms ofProgram
end Uniform2752.Reader.Program
