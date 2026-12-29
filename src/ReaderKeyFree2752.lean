import Uniform2752ReaderPlaceLayers

/-!
# The chain placement does not depend on the key (VacuityAudit7_2752.md §2.3, piece 4)

The key enters `allTrees sk` only through the coefficient requests `wirePrfHt l t g c (seed128 sk)`;
every chain step is computed from earlier chain answers and the coefficients.  So two runs, under
two keys and two tables that agree on every classified (chain) cell and give the same answers at
corresponding coefficient requests (`PrfAgree`), ask the same classified queries and return the
same value (`sim_all`).

* `d0_free`: the distinguished cells `(allSched sk).d0 k` do not depend on `sk` (they are the
  true packets against the all-zero table, where every coefficient request returns `0`).
* `tp_free`: the true packets agree on such a pair of tables.
* `place_free`: placement keeps the agreement on chain cells, so after full placement the true
  packets agree (`tp_placed_free`) and the placed replies are the normalized words at the common
  distinguished cells (`placed_free`).

With `Images.install` answering every coefficient request of key `sk` from the address word
`r addr`, the hypothesis `PrfAgree` holds between any two keys; the grid's `U` and `Δω ω` then
depend only on the exterior.
-/
set_option autoImplicit false

namespace Uniform2752.Reader.KeyFree
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program
open Uniform2752.Reader.Place
open Uniform2752.Reader.Schedule
open Uniform2752.Reader.PlaceLayers
open Alias29.Images.FieldTree (Node coefsM seqM wirePrfHt chainNodeOf startOf grpCalls nGrps)
open Alias29.Images.Tree (seed128 htN)

variable {β : Type}

/-- Two programs, against two tables, ask the same classified queries and return the same value. -/
def Sim (x x' : Query → BitVec 256) (p p' : OracleComp HashSpec β) : Prop :=
  classified cls (queryList x p) = classified cls (queryList x' p') ∧
    evalWithAnswerFn x p = evalWithAnswerFn x' p'

section sim
variable (x x' : Query → BitVec 256)

theorem sim_pure (b : β) : Sim x x' (pure b : OracleComp HashSpec β) (pure b) := ⟨rfl, rfl⟩

theorem sim_bind {γ : Type} (p p' : OracleComp HashSpec β) (f f' : β → OracleComp HashSpec γ)
    (hp : Sim x x' p p') (hf : ∀ b, Sim x x' (f b) (f' b)) : Sim x x' (p >>= f) (p' >>= f') := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [queryList_bind, queryList_bind, classified_append, classified_append, h1, h2,
      (hf _).1]
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, h2]
    exact (hf _).2

theorem sim_query (q q' : Query) (f f' : BitVec 256 → OracleComp HashSpec β)
    (hq : (cls q = none ∧ cls q' = none) ∨ q = q') (hx : x q = x' q')
    (hf : ∀ v, Sim x x' (f v) (f' v)) :
    Sim x x' (liftM (HashSpec.query q) >>= f) (liftM (HashSpec.query q') >>= f') := by
  refine ⟨?_, ?_⟩
  · rw [queryList_cons, queryList_cons, ← hx]
    have hAB := (hf (x q)).1
    rcases hq with ⟨e, e'⟩ | e
    · rw [classified_cons_none cls _ _ e, classified_cons_none cls _ _ e', hAB]
    · subst e
      cases c : cls q with
      | none => rw [classified_cons_none cls _ _ c, classified_cons_none cls _ _ c, hAB]
      | some j => rw [classified_cons_some cls _ _ j c, classified_cons_some cls _ _ j c, hAB]
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
    change evalWithAnswerFn x (f (x q)) = evalWithAnswerFn x' (f' (x' q'))
    rw [← hx]
    exact (hf _).2

theorem sim_seqM {α : Type} (f f' : ℕ → OracleComp HashSpec α) (m : ℕ)
    (hf : ∀ j, j < m → Sim x x' (f j) (f' j)) :
    ∀ n i, i + n ≤ m → Sim x x' (seqM f n i) (seqM f' n i) := by
  intro n
  induction n with
  | zero => intro i _; exact sim_pure x x' _
  | succ n ih =>
    intro i h
    exact sim_bind x x' _ _ _ _ (hf i (by omega)) fun _ =>
      sim_bind x x' _ _ _ _ (ih (i + 1) (by omega)) fun _ => sim_pure x x' _
end sim

/-- The two tables agree on every chain cell. -/
def Agree (x x' : Query → BitVec 256) : Prop := ∀ q, (cls q).isSome → x q = x' q

/-- The two tables give the same answers at corresponding coefficient requests of the two keys. -/
def PrfAgree (sk sk' : SecretKey) (x x' : Query → BitVec 256) : Prop :=
  ∀ l t g c, l < 4 → t < treesL l → g < nGrps l → c < grpCalls l g →
    x (wirePrfHt l t g c (seed128 sk)) = x' (wirePrfHt l t g c (seed128 sk'))

section run
variable (sk sk' : SecretKey) (x x' : Query → BitVec 256) (ha : Agree x x')
  (hp : PrfAgree sk sk' x x')

include hp in
theorem sim_coefs (l t g : ℕ) (hl : l < 4) (ht : t < treesL l) (hg : g < nGrps l) :
    Sim x x' (coefsM (seed128 sk) l t g) (coefsM (seed128 sk') l t g) := by
  unfold coefsM
  refine sim_bind x x' _ _ _ _ ?_ fun _ => sim_pure x x' _
  refine sim_seqM x x' _ _ (grpCalls l g) (fun j hj => ?_) (grpCalls l g) 0 (by omega)
  exact sim_query x x' _ _ _ _ (.inl ⟨cls_prfL _ _ _ _ _ _, cls_prfL _ _ _ _ _ _⟩)
    (hp l t g j hl ht hg hj) fun _ => sim_pure x x' _

variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)

include ha hl ht in
theorem sim_chainL (lf c : ℕ) (ends : List Node) (hlf : lf < htN l) (hc : c < chainsL l) :
    ∀ n st y, st + n + 1 ≤ widthL l c →
      Sim x x' (chainL l t lf c ends st n y) (chainL l t lf c ends st n y) := by
  intro n
  induction n with
  | zero => intro st y _; exact sim_pure x x' _
  | succ n ih =>
    intro st y h
    have hcl := cls_step l t lf c st ends y hl ht hlf hc (by omega)
    refine sim_query x x' _ _ _ _ (.inr rfl) (ha _ (by rw [hcl]; rfl)) fun a => ?_
    exact sim_bind x x' _ _ _ _ (ih (st + 1) _ (by omega)) fun _ => sim_pure x x' _

include ha hl ht in
theorem sim_chainsLs (lf : ℕ) (co : List ℕ) (hlf : lf < htN l) :
    ∀ k c ends, c + k ≤ chainsL l →
      Sim x x' (chainsLs l t lf co k c ends) (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact sim_pure x x' _
  | succ k ih =>
    intro c ends h
    have hw := widthL_pos l c
    exact sim_bind x x' _ _ _ _
      (sim_chainL x x' ha l t hl ht lf c ends hlf (by omega) (widthL l c - 1) 0 _ (by omega))
      fun _ => sim_bind x x' _ _ _ _ (ih (c + 1) _ (by omega)) fun _ => sim_pure x x' _

include ha hp hl ht in
theorem sim_walkL : ∀ k i co, i + k ≤ htN l →
    Sim x x' (walkL sk l t k i co) (walkL sk' l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact sim_pure x x' _
  | succ k ih =>
    intro i co h
    refine sim_bind x x' _ _ _ _ ?_ fun co' =>
      sim_bind x x' _ _ _ _ (sim_chainsLs x x' ha l t hl ht i co' (by omega) (chainsL l) 0 []
        (by omega)) fun _ => sim_bind x x' _ _ _ _ (ih (i + 1) co' (by omega)) fun _ =>
          sim_pure x x' _
    unfold refreshL
    by_cases h0 : i % 12 = 0
    · rw [if_pos h0, if_pos h0]
      exact sim_coefs sk sk' x x' hp l t (i / 12) hl ht (by unfold nGrps; omega)
    · rw [if_neg h0, if_neg h0]
      exact sim_pure x x' _

end run

section all
variable (sk sk' : SecretKey) (x x' : Query → BitVec 256) (ha : Agree x x')
  (hp : PrfAgree sk sk' x x')

include ha hp in
theorem sim_treeSeq (l : ℕ) (hl : l < 4) :
    ∀ k t, t + k ≤ treesL l → Sim x x' (treeSeq sk l k t) (treeSeq sk' l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact sim_pure x x' _
  | succ k ih =>
    intro t h
    exact sim_bind x x' _ _ _ _
      (sim_walkL sk sk' x x' ha hp l t hl (by omega) (htN l) 0 [] (by omega))
      fun _ => ih (t + 1) (by omega)

include ha hp in
/-- Under two keys and two agreeing tables, the full walk asks the same classified queries. -/
theorem sim_all : Sim x x' (allTrees sk) (allTrees sk') := by
  unfold allTrees
  exact sim_bind x x' _ _ _ _ (sim_treeSeq sk sk' x x' ha hp 3 (by decide) _ 0 (by omega))
    fun _ => sim_bind x x' _ _ _ _ (sim_treeSeq sk sk' x x' ha hp 2 (by decide) _ 0 (by omega))
      fun _ => sim_bind x x' _ _ _ _ (sim_treeSeq sk sk' x x' ha hp 1 (by decide) _ 0 (by omega))
        fun _ => sim_treeSeq sk sk' x x' ha hp 0 (by decide) _ 0 (by omega)

include ha hp in
/-- The true packets agree. -/
theorem tp_free (k : ℕ) : (allSched sk).tp k x = (allSched sk').tp k x' := by
  rw [allSched_tp, allSched_tp]
  unfold kth
  rw [(sim_all sk sk' x x' ha hp).1]
end all

/-- The distinguished cells do not depend on the key. -/
theorem ofGood_d0 (inst : DecidableEq Query) {γ : Type} (dflt : Query) (p : OracleComp HashSpec γ)
    (n : ℕ) (hp : Good cls 0 n p) (k : ℕ) :
    (@ofGood γ cls inst dflt p n hp).d0 k = kth cls dflt p k (fun _ => 0) := rfl

theorem d0_free (sk sk' : SecretKey) (k : ℕ) : (allSched sk).d0 k = (allSched sk').d0 k := by
  unfold allSched
  rw [ofGood_d0, ofGood_d0]
  unfold kth
  rw [(sim_all sk sk' (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)).1]

section place
variable (sk sk' : SecretKey)

/-- Placement leaves every coefficient request alone. -/
theorem placed_prf (m : ℕ) (y : Query → BitVec 256) (l t g c : ℕ) :
    (allSched sk).placeUpTo m y (wirePrfHt l t g c (seed128 sk)) =
      y (wirePrfHt l t g c (seed128 sk)) :=
  (allSched sk).placed_off m y _ fun j _ he => by
    have h0 : cls (wirePrfHt l t g c (seed128 sk)) = none := cls_prfL _ _ _ _ _ _
    rw [allSched_cls, h0] at he
    cases he

theorem prf_place (m : ℕ) (y y' : Query → BitVec 256) (hp : PrfAgree sk sk' y y') :
    PrfAgree sk sk' ((allSched sk).placeUpTo m y) ((allSched sk').placeUpTo m y') := by
  intro l t g c hl ht hg hc
  rw [placed_prf, placed_prf]
  exact hp l t g c hl ht hg hc

theorem swap_cls (a b d : Query) (j : ℕ) (ha : cls a = some j) (hb : cls b = some j)
    (hd : (cls d).isSome) : (cls (Equiv.swap a b d)).isSome := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · rw [hb]; rfl
  · rw [ha]; rfl
  · exact hd

theorem swap_on {D α : Type} [DecidableEq D] (S R : Set D) (disj : ∀ d ∈ R, d ∉ S) (d0 : D)
    (h0 : d0 ∈ S) (tp : (D → α) → D) (htp : ∀ x, tp x ∈ S)
    (hread : ∀ x x', (∀ d ∈ R, x d = x' d) → tp x = tp x') (x : D → α) (d : D) :
    (swapStep S R disj d0 h0 tp htp hread).equiv x d = x (Equiv.swap (tp x) d0 d) := rfl

theorem step_free (m : ℕ) (X X' : Query → BitVec 256) (ha : Agree X X')
    (hp : PrfAgree sk sk' X X') : Agree ((allSched sk).step m |>.equiv X)
      ((allSched sk').step m |>.equiv X') := by
  intro d hd
  by_cases hm0 : m < total
  · have hm : m < (allSched sk).n := by rw [allSched_n]; exact hm0
    have hm' : m < (allSched sk').n := by rw [allSched_n]; exact hm0
    have e : (allSched sk).step m = swapStep ((allSched sk).S m) ((allSched sk).R m)
        ((allSched sk).disj m) ((allSched sk).d0 m) ((allSched sk).hd0 m hm) ((allSched sk).tp m)
        ((allSched sk).htp m hm) ((allSched sk).reads m hm) := dif_pos hm
    have e' : (allSched sk').step m = swapStep ((allSched sk').S m) ((allSched sk').R m)
        ((allSched sk').disj m) ((allSched sk').d0 m) ((allSched sk').hd0 m hm')
        ((allSched sk').tp m) ((allSched sk').htp m hm') ((allSched sk').reads m hm') := dif_pos hm'
    have l1 : ((allSched sk).step m).equiv X d =
        X (Equiv.swap ((allSched sk).tp m X) ((allSched sk).d0 m) d) := by
      rw [e]; rfl
    have l2 : ((allSched sk').step m).equiv X' d =
        X' (Equiv.swap ((allSched sk').tp m X') ((allSched sk').d0 m) d) := by
      rw [e']; rfl
    rw [l1, l2, tp_free sk sk' X X' ha hp m, d0_free sk sk' m]
    apply ha
    have h1 := (allSched sk').htp m hm' X'
    have h2 := (allSched sk').hd0 m hm'
    rw [allSched_cls] at h1 h2
    exact swap_cls _ _ d m h1 h2 hd
  · have hm : ¬ m < (allSched sk).n := by rw [allSched_n]; exact hm0
    have hm' : ¬ m < (allSched sk').n := by rw [allSched_n]; exact hm0
    have e : (allSched sk).step m = Sched.idStep := dif_neg hm
    have e' : (allSched sk').step m = Sched.idStep := dif_neg hm'
    rw [e, e']
    exact ha d hd

/-- Placement keeps the agreement on chain cells. -/
theorem place_free (y y' : Query → BitVec 256) (ha : Agree y y') (hp : PrfAgree sk sk' y y') :
    ∀ m, Agree ((allSched sk).placeUpTo m y) ((allSched sk').placeUpTo m y') := by
  intro m
  induction m with
  | zero => exact ha
  | succ m ih =>
    intro d hd
    rw [Sched.placeUpTo_succ, Sched.placeUpTo_succ]
    exact step_free sk sk' m _ _ ih (prf_place sk sk' m y y' hp) d hd

/-- After full placement the true packets do not depend on the key. -/
theorem tp_placed_free (y y' : Query → BitVec 256) (ha : Agree y y') (hp : PrfAgree sk sk' y y')
    (k : ℕ) :
    (allSched sk).tp k ((allSched sk).placeUpTo total y) =
      (allSched sk').tp k ((allSched sk').placeUpTo total y') :=
  tp_free sk sk' _ _ (place_free sk sk' y y' ha hp total) (prf_place sk sk' total y y' hp) k

/-- The placed reply at every true packet is the normalized word at the common distinguished cell. -/
theorem placed_free (y : Query → BitVec 256) (k : ℕ) (hk : k < total) :
    (allSched sk).placeUpTo total y ((allSched sk).tp k ((allSched sk).placeUpTo total y)) =
      y ((allSched sk').d0 k) := by
  rw [← d0_free sk sk' k]
  have h := all_placed sk y k hk
  rw [allSched_n] at h
  exact h
end place

#print axioms sim_all
#print axioms d0_free
#print axioms tp_placed_free
#print axioms placed_free
end Uniform2752.Reader.KeyFree
