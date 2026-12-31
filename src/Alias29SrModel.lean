import Alias29SrTwins
import Alias29SrSpec
import Alias29PortSignerScan
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.Match (disc)
/-- What the lazy phase knows at a node. `seen`: examined inputs with their values, oldest first. `xs`, `ys`: entries read from the children, oldest first;
`q`: pairs found and not yet hashed. -/
inductive St
  | tip (seen : List Node)
  | join (seen : List ((Node × Node) × Node)) (l r : St) (xs ys : List VT) (q : List (VT × VT))

def St.init : Tr → St
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) [] [] []

/-- The part of a `join` state that the search for pairs changes. -/
structure Half where
  l : St
  r : St
  xs : List VT
  ys : List VT
  q : List (VT × VT)

/-- Read entries, left and right in turn, until a pair is found. -/
def fillM (b : Nat) (nl nr : St → OracleComp HashSpec (Option VT × St)) : Nat → Half → OracleComp HashSpec (Bool × Half)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.xs.length = h.ys.length then do
      let (x, l') ← nl h.l
      match x with
      | none => pure (false, { h with l := l' })
      | some x => fillM b nl nr fuel { h with l := l', xs := h.xs ++ [x], q := (h.ys.filter fun y => agree b x.val y.val).map fun y => (x, y) }
    else do
      let (y, r') ← nr h.r
      match y with
      | none => pure (false, { h with r := r' })
      | some y => fillM b nl nr fuel { h with r := r', ys := h.ys ++ [y], q := (h.xs.filter fun x => agree b x.val y.val).map fun x => (x, y) }

/-- The next entry of node `(k, i)`; `none` if the list is full or the new value has a twin. -/
def nextM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (Option VT × St)
  | .tip r, k, i, .tip seen =>
    if seen.length < r then do
      let a ← hQuery (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
      let v := merkleNodeOf a
      pure (if seen.contains v then none else some (.low v seen.length), .tip (seen ++ [v]))
    else pure (none, .tip seen)
  | .join b n tl tr, k, i, .join seen l r xs ys q =>
    if seen.length < n then do
      let (ok, h) ← fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let a ← hQuery (c.ask k i 0 p.1.val p.2.val)
          let v := merkleNodeOf a
          pure (if (seen.map Prod.snd).contains v then none else some (.up v p.1 p.2), .join (seen ++ [((p.1.val, p.2.val), v)]) h.l h.r h.xs h.ys q')
      | _, _ => pure (none, .join seen h.l h.r h.xs h.ys h.q)
    else pure (none, .join seen l r xs ys q)
  | _, _, _, s => pure (none, s)

/-- Run `f` over a list. -/
def forL {α β : Type} (f : α → OracleComp HashSpec β) : List α → OracleComp HashSpec (List β)
  | [] => pure []
  | a :: as => do
      let b ← f a
      let bs ← forL f as
      pure (b :: bs)

/-- All pairs of two lists that agree in `b` bits. -/
def pairs (b : Nat) (L R : List VT) : List (VT × VT) := L.flatMap fun x => (R.filter fun y => agree b x.val y.val).map fun y => (x, y)

/-- Entries whose value occurs once among the examined values `ex`. -/
def lone (ex : List Node) (l : List VT) : List VT := l.filter fun x => ex.count x.val == 1

/-- The first `n` pairs of two lists, in the order in which the lazy phase finds them. -/
def dl (b n : Nat) (X Y : List Node) : List (Node × Node) := (disc (agree b) X Y (X.length + Y.length)).take n

/-- Hash the inputs that are not in the memory `m`, and add them. -/
def addM (c : Ctx) (k i : Nat) : List (Node × Node) → List ((Node × Node) × Node) → OracleComp HashSpec (List ((Node × Node) × Node))
  | [], m => pure m
  | p :: ps, m =>
    if (m.lookup p).isSome then addM c k i ps m
    else do
      let a ← hQuery (c.ask k i 0 p.1 p.2)
      addM c k i ps (m ++ [(p, merkleNodeOf a)])

/-- Complete list and usable entries of node `(k, i)`, after a lazy phase that ended in the given state. -/
def batchM (c : Ctx) : Tr → Nat → Nat → St → OracleComp HashSpec (List Node × List VT)
  | .tip r, k, i, .tip seen => do
      let new ← forL (fun n => do
        let a ← hQuery (c.ask k i n (c.lv k i).1 (c.lv k i).2)
        pure (merkleNodeOf a)) ((List.range r).drop seen.length)
      let vs := seen ++ new
      pure (vs, lone vs ((List.range r).map fun n => .low (vs.getD n 0) n))
  | .join b n tl tr, k, i, .join seen l r _ _ _ => do
      let L ← batchM c tl (k - 1) (2 * i) l
      let R ← batchM c tr (k - 1) (2 * i + 1) r
      let F := dl b n L.1 R.1
      let C := (pairs b L.2 R.2).take n
      let m ← addM c k i (F ++ C.map fun p => (p.1.val, p.2.val)) seen
      let g := fun p : Node × Node => (m.lookup p).getD 0
      pure (F.map g, lone (m.map Prod.snd) (C.map fun p => .up (g (p.1.val, p.2.val)) p.1 p.2))
  | _, _, _, _ => pure ([], [])

/-- **The search**: the two matched nodes below the root `(k, 0)`. -/
def searchM (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩
      match h.q with
      | p :: _ => pure (some p)
      | [] => do
          let L ← batchM c tl (k - 1) 0 h.l
          let R ← batchM c tr (k - 1) 1 h.r
          pure (pairs b L.2 R.2).head?
/-- Honest choice at every node: matched siblings, and every value is the hash of what lies below it. -/
def VT.Good (h : Hash) (c : Ctx) : Tr → Nat → Nat → VT → Prop
  | .tip r, k, i, .low v n => n < r ∧ v = merkleNodeOf (h (c.ask k i n (c.lv k i).1 (c.lv k i).2))
  | .join b _ tl tr, k, i, .up v x y => agree b x.val y.val = true ∧ v = merkleNodeOf (h (c.ask k i 0 x.val y.val)) ∧
      Good h c tl (k - 1) (2 * i) x ∧ Good h c tr (k - 1) (2 * i + 1) y
  | _, _, _, _ => False

/-- Result of a whole search. -/
def PairGood (h : Hash) (c : Ctx) : Tr → Nat → VT × VT → Prop
  | .join b _ tl tr, k, p => agree b p.1.val p.2.val = true ∧ p.1.Good h c tl (k - 1) 0 ∧ p.2.Good h c tr (k - 1) 1
  | _, _, _ => False
/-! ### Calls of a run -/

/-- Hash calls of `p` under `h`, in order. -/
def asked {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

@[simp] theorem asked_pure (h : Hash) {α : Type} (a : α) : asked h (pure a : OracleComp HashSpec α) = [] := rfl
@[simp] theorem asked_hQuery (h : Hash) (q : Query) : asked h (hQuery q) = [q] := rfl
theorem asked_bind (h : Hash) {α β : Type} (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    asked h (p >>= f) = asked h p ++ asked h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: asked h (k (h q) >>= f) = q :: (asked h (k (h q)) ++ asked h (f (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

end Alias29.Images.FieldTree.Sr

/-!
# The matched search with a twin rule that can be proved (`SignerSearch.lean`)

`searchM` has the type of `searchM` and the same lazy phase. The second phase (`batchM`) differs: every node first completes the list that the lazy
phase reads from (`full`), and drops a value if any input that the node has examined has the same value. So what a node examines depends only on the
hashes strictly below it, and `SearchAll.full_fail` applies. Answers are reused; a node examines at most `2 n` inputs, so `Tr.hard` stays.

`E` (complete lists), `UV` (usable values), `Lz`, `Lx` (examined inputs after the lazy and after the second phase) say what the program computes
for a fixed hash.
-/

namespace Alias29.Images.FieldTree.Sr.Signer

open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images.FieldTree.Sr (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon)

/-! ### Model for a fixed hash -/

section
variable (h : Hash) (c : Ctx)

/-- Value of a nonce node with nonce `n`, and of an inner node with children `p`. -/
def tv (k i n : Nat) : Node := merkleNodeOf (h (c.ask k i n (c.lv k i).1 (c.lv k i).2))
def jv (k i : Nat) (p : Node × Node) : Node := merkleNodeOf (h (c.ask k i 0 p.1 p.2))

/-- Complete list of values of a node. -/
def E : Tr → Nat → Nat → List Node
  | .tip r, k, i => (List.range r).map (tv h c k i)
  | .join b n l r, k, i => (dl b n (E l (k - 1) (2 * i)) (E r (k - 1) (2 * i + 1))).map (jv h c k i)

/-- All pairs of the children, and the half-steps until `m` pairs are found. -/
def D (b : Nat) (l r : Tr) (k i : Nat) : List (Node × Node) :=
  disc (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) ((E h c l (k - 1) (2 * i)).length + (E h c r (k - 1) (2 * i + 1)).length)
def ta (b : Nat) (l r : Tr) (k i m : Nat) : Nat := tauH (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) m

/-- Usable values of a node in the second phase. -/
def UV : Tr → Nat → Nat → List Node
  | .tip r, k, i => lon (E h c (.tip r) k i) (E h c (.tip r) k i)
  | .join b n l r, k, i =>
    let C := (prs (agree b) (UV l (k - 1) (2 * i)) (UV r (k - 1) (2 * i + 1))).take n
    lon ((((D h c b l r k i).take n ++ C).dedup).map (jv h c k i)) (C.map (jv h c k i))

/-- Examined inputs, node by node. -/
inductive Lt
  | tip (l : List Nat)
  | join (J : List (Node × Node)) (a b : Lt)

/-- The calls of examined inputs. -/
def Lt.qs : Lt → Nat → Nat → List Query
  | .tip l, k, i => l.map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2
  | .join J a b, k, i => J.map (fun p => c.ask k i 0 p.1 p.2) ++ (a.qs (k - 1) (2 * i) ++ b.qs (k - 1) (2 * i + 1))

/-- Examined inputs of a state. -/
def lt : St → Lt
  | .tip seen => .tip (List.range seen.length)
  | .join seen l r _ _ _ => .join (seen.map Prod.fst) (lt l) (lt r)

/-- Examined inputs when the lazy phase has read `m` entries of the node. -/
def Lz : Tr → Nat → Nat → Nat → Lt
  | .tip _, _, _, m => .tip (List.range m)
  | .join b _ l r, k, i, m => .join ((D h c b l r k i).take m) (Lz l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2))
      (Lz r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2))

/-- Examined inputs after the second phase. -/
def Lx : Tr → Nat → Nat → Lt
  | .tip r, _, _ => .tip (List.range r)
  | .join b n l r, k, i => .join ((D h c b l r k i).take n ++ (prs (agree b) (UV h c l (k - 1) (2 * i)) (UV h c r (k - 1) (2 * i + 1))).take n).dedup
      (Lx l (k - 1) (2 * i)) (Lx r (k - 1) (2 * i + 1))

/-- A chosen node made of examined inputs; no other examined input of the same node has the same value. -/
def Alone : Tr → Nat → Nat → Lt → VT → Prop
  | .tip r, k, i, .tip l, .low v n => n < r ∧ v = tv h c k i n ∧ n ∈ l ∧ ∀ n' ∈ l, tv h c k i n' = v → n' = n
  | .join b _ tl tr, k, i, .join J x y, .up v a a' => agree b a.val a'.val = true ∧ v = jv h c k i (a.val, a'.val) ∧ (a.val, a'.val) ∈ J ∧
      (∀ p ∈ J, jv h c k i p = v → p = (a.val, a'.val)) ∧ Alone tl (k - 1) (2 * i) x a ∧ Alone tr (k - 1) (2 * i + 1) y a'
  | _, _, _, _, _ => False

theorem Alone.good : ∀ {t : Tr} {k i : Nat} {L : Lt} {v : VT}, Alone h c t k i L v → v.Good h c t k i
  | .tip _, _, _, .tip _, .low _ _, e => ⟨e.1, e.2.1⟩
  | .join .., _, _, .join .., .up .., e => ⟨e.1, e.2.1, e.2.2.2.2.1.good, e.2.2.2.2.2.good⟩
  | .tip _, _, _, .tip _, .up .., e => e.elim
  | .tip _, _, _, .join .., _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .tip _, _, e => by cases ‹VT› <;> exact e.elim
  | .join .., _, _, .join .., .low .., e => e.elim

/-- Number of calls. -/
def Lt.sz : Lt → Nat
  | .tip l => l.length
  | .join J a b => J.length + (a.sz + b.sz)
theorem Lt.length_qs : ∀ (L : Lt) (k i : Nat), (L.qs c k i).length = L.sz
  | .tip _, _, _ => List.length_map _
  | .join J a b, k, i => by simp only [qs, sz, List.length_append, List.length_map, length_qs a, length_qs b]

end
end Alias29.Images.FieldTree.Sr.Signer

