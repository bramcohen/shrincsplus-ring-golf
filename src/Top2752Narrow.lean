import Top2752Recovery
import Top2752KeygenTie

/-!
# The scan root's nodes fit the machine pair

Status: proves that both nodes of every result of `Top.root scanFull sk`, under every hash, are
below `131 * 2^120`, so `KeygenTie.narrow` loses nothing on them; not shown: anything about the
image.

Statement.
* `Heap.Small H`: every entry value of every heap node is `InMerkle` (below `131 * 2^120`).
* `flatten_small`: a first-pass state with small lists lays out to a small heap;
  `batchNode_small` and `batchDown_small`: the recovery keeps the heap small (every new entry is
  a `merkleNodeOf` answer).
* `recover_small`: a recovered pair has small values; `fullPass_small`: so has every pair of both
  passes (the first pass by `fillP_good` and `decide1_picked`).
* `root_small`: if `evalWithAnswerFn h (Top.root scanFull sk) = some p`, both nodes of `p` are
  small.
* `narrow_val`: a small node survives `setWidth 128` then `setWidth 129`; `root_narrow`: so
  widening `narrow p` back gives `p` for every root result `p`.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf InMerkle inMerkle_merkleNodeOf)
set_option autoImplicit false

/-- Every entry value of a list is small. -/
def EsSmall (es : List Ent) : Prop := ∀ e ∈ es, InMerkle e.v

/-- Every entry value of every heap node is small. -/
def Heap.Small (H : Heap) : Prop := ∀ j, EsSmall (H j).es

theorem atE_small {es : List Ent} (h : EsSmall es) (i : Nat) : InMerkle (atE es i) := by
  unfold atE
  by_cases hi : i < es.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    show (0 : Node).toNat < _
    decide

theorem esSmall_snoc {es : List Ent} {e : Ent} (h : EsSmall es) (he : InMerkle e.v) :
    EsSmall (es ++ [e]) := by
  intro x hx
  rcases List.mem_append.mp hx with x1 | x1
  · exact h x x1
  · rw [List.mem_singleton.mp x1]; exact he

theorem setH_small {H : Heap} (hH : H.Small) {x : NodeB} (hx : EsSmall x.es) (j : Nat) :
    (setH H j x).Small := by
  intro i
  unfold setH
  split
  · exact hx
  · exact hH i

theorem flatten_small : ∀ (S : Shape) (st : St) (H : Heap), st.Small → H.Small →
    (flatten S st H).Small
  | .tip j, .tip es, _, hs, hH => setH_small hH (show EsSmall es from hs) j
  | .join j sl sr, .join es l r _ _, _, hs, hH =>
    flatten_small sr r _ hs.2.2
      (flatten_small sl l _ hs.2.1 (setH_small hH (show EsSmall es from hs.1) j))
  | .tip _, .join _ _ _ _ _, _, _, hH => hH
  | .join _ _ _, .tip _, _, _, hH => hH

section Eval
variable (h : Hash) (T : List (Node × Node × Node))

theorem askB_small (j : Nat) (le re : List Ent) (p : Nat × Nat) :
    InMerkle (evalWithAnswerFn h (askB j le re p)).v := by
  simp only [askB, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact inMerkle_merkleNodeOf _

theorem tipsB_small (j : Nat) : ∀ (m : Nat) (es : List Ent), EsSmall es →
    EsSmall (evalWithAnswerFn h (tipsB T j m es))
  | 0, es, hs => hs
  | m + 1, es, hs => by
    simp only [tipsB, evalWithAnswerFn_bind]
    refine tipsB_small j m _ (esSmall_snoc hs ?_)
    simp only [tipP, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact inMerkle_merkleNodeOf _

theorem moreB_small (j n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)), EsSmall es →
      EsSmall (evalWithAnswerFn h (moreB j n le re X Y fuel es s q))
  | 0, es, _, _, hs => hs
  | fuel + 1, es, s, q, hs => by
    unfold moreB
    split
    · exact hs
    · split
      · simp only [evalWithAnswerFn_bind]
        exact moreB_small j n le re X Y fuel _ _ _ (esSmall_snoc hs (askB_small h j le re _))
      · split
        · exact moreB_small j n le re X Y fuel _ _ _ hs
        · exact hs

theorem useB_small (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat), EsSmall es →
      EsSmall (evalWithAnswerFn h (useB j le re F ps es out)).1
  | [], es, out, hs => hs
  | p :: ps, es, out, hs => by
    unfold useB
    split
    · exact useB_small j le re F ps _ _ hs
    · simp only [evalWithAnswerFn_bind]
      exact useB_small j le re F ps _ _ (esSmall_snoc hs (askB_small h j le re _))

theorem batchNode_small (j : Nat) (H : Heap) (hH : H.Small) :
    (evalWithAnswerFn h (batchNode T j H)).Small := by
  unfold batchNode
  split
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact setH_small hH (tipsB_small h T j _ _ (hH j)) j
  · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact setH_small hH (useB_small h j _ _ _ _ _ _ (moreB_small h j _ _ _ _ _ _ _ _ _ (hH j))) j

theorem batchDown_small : ∀ (n : Nat) (H : Heap), H.Small →
    (evalWithAnswerFn h (batchDown T n H)).Small
  | 0, H, hH => hH
  | n + 1, H, hH => by
    simp only [batchDown, evalWithAnswerFn_bind]
    exact batchDown_small n _ (batchNode_small h T _ H hH)

theorem rootPick_small {H : Heap} (hH : H.Small) {a b : Tree} (e : rootPick H = some (a, b)) :
    InMerkle a.val ∧ InMerkle b.val := by
  unfold rootPick at e
  cases hp : (pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use).head? with
  | none => rw [hp] at e; cases e
  | some p =>
    rw [hp] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [pickH_val, pickH_val]
    exact ⟨atE_small (hH 2) _, atE_small (hH 3) _⟩

theorem recover_small (x : Half) (hl : x.l.Small) (hr : x.r.Small) {a b : Tree}
    (e : evalWithAnswerFn h (recover T x) = some (a, b)) : InMerkle a.val ∧ InMerkle b.val := by
  simp only [recover, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  refine rootPick_small (batchDown_small h T 822 _ ?_) e
  exact flatten_small _ _ _ hr (flatten_small _ _ _ hl fun _ _ hm => absurd hm List.not_mem_nil)

theorem fullPass_small {a b : Tree} (e : evalWithAnswerFn h (fullPass T) = some (a, b)) :
    InMerkle a.val ∧ InMerkle b.val := by
  have g := fillP_good h 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (nextP_keeps h T _) (nextP_keeps h T _) (rootShapes.1.cap + rootShapes.2.cap)
    ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
    ⟨init_small _, init_small _, fun p hp => absurd hp List.not_mem_nil⟩
  unfold fullPass firstPass at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  generalize evalWithAnswerFn h (fillP 1 (nextP T rootShapes.1) (nextP T rootShapes.2)
    (rootShapes.1.cap + rootShapes.2.cap) ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩) = x
    at e g
  cases hd : decide1 x.2 with
  | picked a' b' =>
    rw [hd] at e
    simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ha, hb, _⟩ := decide1_picked g hd
    exact ⟨ha, hb⟩
  | retry y =>
    rw [hd] at e
    rw [decide1_retry hd] at e
    exact recover_small h T x.2 g.1 g.2.1 e

end Eval

theorem root_small (h : Hash) (sk : SecretKey) {p : Node × Node}
    (e : evalWithAnswerFn h (root scanFull sk) = some p) : InMerkle p.1 ∧ InMerkle p.2 := by
  unfold root at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map] at e
  cases ho : evalWithAnswerFn h (scanFull.run (triples (evalWithAnswerFn h (leaves sk)))) with
  | none => rw [ho] at e; cases e
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [ho] at e
    have e' : some (scanFull.pair (a, b)) = some p := e
    cases Option.some.inj e'
    exact fullPass_small h _ ho

theorem narrow_val {x : Node} (hx : InMerkle x) : (x.setWidth 128).setWidth 129 = x := by
  apply BitVec.eq_of_toNat_eq
  have lt : x.toNat < 2^128 := lt_of_lt_of_le hx (by decide)
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by omega)]

/-- Widening the narrowed pair of a root result gives it back. -/
theorem root_narrow (h : Hash) (sk : SecretKey) {p : Node × Node}
    (e : evalWithAnswerFn h (root scanFull sk) = some p) :
    ((KeygenTie.narrow p).1.setWidth 129, (KeygenTie.narrow p).2.setWidth 129) = p := by
  obtain ⟨h1, h2⟩ := root_small h sk e
  simp only [KeygenTie.narrow, narrow_val h1, narrow_val h2]

end Alias29.U2752.Top
