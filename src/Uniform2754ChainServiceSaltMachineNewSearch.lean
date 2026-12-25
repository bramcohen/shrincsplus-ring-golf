import Alias29SrSpec
import Alias29ColumnFamilyLocate
import Uniform2753TopSites
import Uniform2754ChainServiceGroupNewLeaf

namespace Uniform2753.Service.Crown
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.CodeW
open Alias29.Shortage Alias29.U2753 OracleComp OracleSpec
open Alias29.Shortage.Keys.Family (Location)
open Alias29.Images.FieldTree (packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF wireCircuit)
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Images.FieldTree.Sr (PEnt PSt HalfP loneP)
open Alias29.Contest
open Uniform2753.Top (TopSites Tape)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 165000
set_option maxRecDepth 1200
set_option exponentiation.threshold 9600
set_option pp.maxSteps 450
set_option linter.unusedSimpArgs false

abbrev Slot := Keys.Family.Site
def zeros : Keys.Family.Leaves := fun _ _ => (0,0)
def index (x : Slot) := if x.k = 1 then x.i else 156+x.i
def deep (k i : ℕ) := (k = 1 ∧ i < 312) ∨ (k = 2 ∧ 156 ≤ i ∧ i < 256)
instance (k i) : Decidable (deep k i) := by unfold deep; infer_instance

def slot := Uniform2753.Top.logical zeros

def parent (x : Slot) : Location := ⟨2,3,0,x.i,x.k-2,0,x.a,x.b⟩
def body (f : ℕ → List Node) (x : Slot) : Query :=
  if deep x.k x.i then Leaf.first 3 0 (index x) x.n (f (index x)) else (parent x).query

/-- A single construction with physical and assigned-table interpretations.
    Both interpretations accumulate the number of compressions, repeats included. -/
structure Plan (J α : Type) where
  emit : (J → Query) → Leaf.Effect α
  run : (J → Ans) → α × ℕ
  correct : ∀ h : Hash, ∀ e : J → Query,
    evalWithAnswerFn h (emit e) = (run (fun j => h (e j))).1 ∧
    calls h (emit e) = (run (fun j => h (e j))).2

namespace Plan
variable {J α β : Type}
def unit (x : α) : Plan J α :=
  ⟨fun _ => pure x, fun _ => (x,0), by
    intro h e
    exact ⟨evalWithAnswerFn_pure ..,calls_pure ..⟩⟩

def seq (p : Plan J α) (k : α → Plan J β) : Plan J β :=
  ⟨fun e => (p.emit e) >>= fun a => (k a).emit e,
   fun t => (((k (p.run t).1).run t).1, (p.run t).2 + ((k (p.run t).1).run t).2), by
    intro h e
    have hp := p.correct h e
    simp only [evalWithAnswerFn_bind,calls_bind,hp.1,hp.2]
    have hk := (k (p.run (fun j => h (e j))).1).correct h e
    exact ⟨hk.1,congrArg (fun n => (p.run (fun j => h (e j))).2 + n) hk.2⟩⟩

instance : Monad (Plan J) where
  pure := unit
  bind := seq

def ask (j : J) : Plan J Ans :=
  ⟨fun e => Alias29.Contest.hQuery (e j), fun t => (t j,1),
    fun h e => ⟨rfl,calls_hQuery ..⟩⟩

theorem val (x : α) (t : J → Ans) : (pure x : Plan J α).run t = (x,0) := rfl
theorem bind (p : Plan J α) (k : α → Plan J β) (t : J → Ans) :
    (p >>= k).run t =
    (((k (p.run t).1).run t).1,(p.run t).2 + ((k (p.run t).1).run t).2) := rfl
theorem single (j : J) (t : J → Ans) : (ask j).run t = (t j,1) := rfl
end Plan

def matchesAt (b : ℕ) (x y : Node) : Bool :=
  Uniform2753.Top.label b x == Uniform2753.Top.label b y

def init : Shp → PSt
  | .tip _ => .tip []
  | .join _ _ l r => .join [] (init l) (init r) 0 []

abbrev AtNode (s : Shp) := Address s ⊕ Inp Node s
variable {J : Type}
def newP (b : Nat) (X Y : List PEnt) (s : Nat) : List (Nat × Nat) :=
  if s % 2 = 0 then
    match X[s / 2]? with
    | none => []
    | some x => ((List.range (min (s / 2) Y.length)).filter fun j => matchesAt b x.v (Y.getD j default).v).map fun j => (s / 2, j)
  else
    match Y[s / 2]? with
    | none => []
    | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun j => matchesAt b (X.getD j default).v y.v).map fun j => (j, s / 2)

/-- Read until a pair waits [`m1_look`]; `false` if a child has no entry left. -/
def fillP (b : Nat) (nl nr : PSt → Plan J (Bool × PSt)) : Nat → HalfP → Plan J (Bool × HalfP)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.s % 2 = 0 then do
      let (ok, l') ← nl h.l
      if ok then fillP b nl nr fuel ⟨l', h.r, h.s + 1, newP b l'.es h.r.es h.s⟩ else pure (false, { h with l := l' })
    else do
      let (ok, r') ← nr h.r
      if ok then fillP b nl nr fuel ⟨h.l, r', h.s + 1, newP b h.l.es r'.es h.s⟩ else pure (false, { h with r := r' })


def askP (q : Node × Node → J) (l r : PSt) (p : ℕ × ℕ) : Plan J PEnt := do
  let a ← Plan.ask (q (l.at' p.1, r.at' p.2))
  pure ⟨merkleNodeOf a,p.1,p.2⟩

def tipP (j : J) : Plan J PEnt := do
  let a ← Plan.ask j
  pure ⟨merkleNodeOf a,0,0⟩

def nextP : (s : Shp) → (AtNode s → J) → PSt → Plan J (Bool × PSt)
  | .tip r, q, .tip es =>
    if h : es.length < r then do
      let e ← tipP (q (.inr (Fin.mk es.length h)))
      pure (true, .tip (es ++ [e]))
    else pure (false, .tip es)
  | .join b n tl tr, f, .join es l r s q =>
    if es.length < n then do
      let (ok, h) ← fillP b (nextP tl (fun j => f (.inl (Sum.inl j))))
        (nextP tr (fun j => f (.inl (Sum.inr j)))) (tl.cap + tr.cap) ⟨l, r, s, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let e ← askP (fun x => f (.inr x)) h.l h.r p
          pure (true, .join (es ++ [e]) h.l h.r h.s q')
      | _, _ => pure (false, .join es h.l h.r h.s h.q)
    else pure (false, .join es l r s q)
  | _, _, st => pure (false, st)

def tipsP {r : ℕ} (q : Fin r → J) : ℕ → List PEnt → Plan J (List PEnt)
  | 0, es => pure es
  | m + 1, es =>
    if h : es.length < r then do
      let e ← tipP (q ⟨es.length,h⟩)
      tipsP q m (es ++ [e])
    else pure es

/-- Complete list of a node [`m2_more`]: the lazy reads go on over the complete lists `X`, `Y` of the children. -/
def moreP (f : Node × Node → J) (b n : Nat) (l r : PSt) (X Y : List PEnt) : Nat → List PEnt → Nat → List (Nat × Nat) → Plan J (List PEnt)
  | 0, es, _, _ => pure es
  | fuel + 1, es, s, q =>
    if n ≤ es.length then pure es
    else match q with
      | p :: q' => do
          let e ← askP f l r p
          moreP f b n l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP f b n l r X Y fuel es (s + 1) (newP b X Y s) else pure es

theorem more_step (f : Node × Node → J) (b n : ℕ) (l r : PSt) (X Y : List PEnt)
    (fuel : ℕ) (es : List PEnt) (s : ℕ) (q : List (ℕ × ℕ)) :
    moreP f b n l r X Y (fuel + 1) es s q =
      if n ≤ es.length then pure es else match q with
      | p :: q' => askP f l r p >>= fun a => moreP f b n l r X Y fuel (es ++ [a]) s q'
      | [] => if s < X.length + Y.length then moreP f b n l r X Y fuel es (s + 1) (newP b X Y s) else pure es := by
  cases q <;> rfl

/-- Pairs of usable entries `L`, `R` that match, in the order of `L`, then of `R` [`m2_x`, `m2_y`, `m2_root`]. -/
def pairsP (b : Nat) (l r : PSt) (L R : List Nat) : List (Nat × Nat) :=
  L.flatMap fun x => (R.filter fun y => matchesAt b (l.at' x) (r.at' y)).map fun y => (x, y)

/-- Entries of the pairs `ps`: one of the complete list `F` if it has the same indices [`ms_mark`], else a new one, added to `es`. Their indices go to `out`. -/
def useP (f : Node × Node → J) (l r : PSt) (F : List PEnt) : List (Nat × Nat) → List PEnt → List Nat → Plan J (List PEnt × List Nat)
  | [], es, out => pure (es, out)
  | p :: ps, es, out =>
    match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => useP f l r F ps es (out ++ [j])
    | none => do
        let e ← askP f l r p
        useP f l r F ps (es ++ [e]) (out ++ [es.length])


def batchP : (s : Shp) → (AtNode s → J) → PSt → Plan J (PSt × Nat × List Nat)
  | .tip r, f, .tip es => do
      let es ← tipsP (r:=r) (fun j => f (.inr j)) (r - es.length) es
      pure (.tip es, es.length, loneP es (List.range es.length))
  | .join b n tl tr, f, .join es l r s q => do
      let (l, nl, ul) ← batchP tl (fun j => f (.inl (Sum.inl j))) l
      let (r, nr, ur) ← batchP tr (fun j => f (.inl (Sum.inr j))) r
      let F ← moreP (fun x => f (.inr x)) b n l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
      let (es, out) ← useP (fun x => f (.inr x)) l r F ((pairsP b l r ul ur).take n) F []
      pure (.join es l r s q, F.length, loneP es out)
  | _, _, st => pure (st, 0, [])

abbrev Result := Option (Node × Node)

def searchP : (s : Shp) → Plan (Address s) Result
  | .tip _ => pure none
  | .join b _ tl tr => do
      let (_, h) ← fillP b (nextP tl Sum.inl) (nextP tr Sum.inr) (tl.cap + tr.cap)
        ⟨init tl, init tr, 0, []⟩
      match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.at' p.1, h.r.at' p.2))
      | _, _ => do
          let (l, _, ul) ← batchP tl Sum.inl h.l
          let (r, _, ur) ← batchP tr Sum.inr h.r
          pure ((pairsP b l r ul ur).head?.map fun p => (l.at' p.1, r.at' p.2))

attribute [local irreducible] searchP evalWithAnswerFn calls Uniform2753.Top.root assign

def searchCore (s : Shp) (q : Address s → Query) : Leaf.Effect Result :=
  (searchP s).emit q

def interpretCore (s : Shp) (o : Shp.Orc Node Ans s) : Result × ℕ :=
  (searchP s).run ((assign s).symm o)

def search (f : ℕ → List Node) : Leaf.Effect Result :=
  searchCore Uniform2753.Top.root (fun j => body f (slot j))

def interpret (o : Uniform2753.Top.Tape) : Result × ℕ :=
  interpretCore Uniform2753.Top.root o

theorem Plan.restore {A : Type} (p : Plan J Result) (h : Hash) (e : J → Query)
    (u : (J → Ans) ≃ A) :
    let x := p.run (u.symm (u (fun j => h (e j))))
    evalWithAnswerFn h (p.emit e) = x.1 ∧ calls h (p.emit e) = x.2 := by
  rw [Equiv.symm_apply_apply]
  exact p.correct h e

theorem search_read_general (s : Shp) (e : Address s → Query) (h : Hash) :
    let o := assign s (fun j => h (e j))
    let v := interpretCore s o
    evalWithAnswerFn h (searchCore s e) = v.1 ∧ calls h (searchCore s e) = v.2 :=
  (searchP s).restore h e (assign s)

attribute [local irreducible] searchCore interpretCore
theorem search_read (h : Hash) (f : ℕ → List Node) :
    let o := assign Uniform2753.Top.root (fun j => h (body f (slot j)))
    evalWithAnswerFn h (search f) = (interpret o).1 ∧ calls h (search f) = (interpret o).2 := by
  unfold search interpret
  exact search_read_general Uniform2753.Top.root (fun j => body f (slot j)) h

theorem body_eq (f g : ℕ → List Node) (eq : ∀ lf < 412, f lf = g lf) (x : Slot) :
    body f x = body g x := by
  unfold body
  split
  next h =>
    have lt : index x < 412 := by unfold index; unfold deep at h; split <;> omega
    rw [eq _ lt]
  · rfl

theorem search_eq_general (s : Shp) (w : Address s → Slot) (f g : ℕ → List Node)
    (eq : ∀ lf < 412, f lf = g lf) :
    searchCore s (fun j => body f (w j)) = searchCore s (fun j => body g (w j)) :=
  congrArg (searchCore s) (funext (fun j => body_eq f g eq (w j)))

theorem search_eq (f g : ℕ → List Node) (eq : ∀ lf < 412, f lf = g lf) :
    search f = search g :=
  by unfold search; exact search_eq_general Uniform2753.Top.root slot f g eq

#print axioms search_read
#print axioms search_eq
end
end Uniform2753.Service.Crown

