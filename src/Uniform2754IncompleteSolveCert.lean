import Uniform2754IncompleteSolveEval
import Lean.Elab.Command
/-!
Certificates for `solve` over all the nodes of one list of width classes (judeallred-f1, CH40b).

A certificate is one search tree per class level `d` (the classes `cl.drop d`), keyed by
`v * 32 + L`, holding the entry (`IncompleteSolveEval.Entry`) of the node with demand `v` and `L`
names.  `chk` recomputes an entry with `nodeVal` from the tree of the next level and compares;
`chain` turns the checks of all levels into `LevelRep` at every level: every entry the tree returns
represents `solve` there.  The trees themselves are not trusted: they are only read through `chk`.

`gen` computes a certificate (the reachable keys of each level from the roots, the scores bottom-up,
the nodes whose polynomial is needed top-down, then the polynomials bottom-up).  It is meant to be
run by `eval%`, and its output is only used through `chk`.
-/
namespace Uniform2754.IncompleteSolveCert

open Finset IncompleteSlots IncompletePoly2 IncompleteSolveEval

/-- A search tree of entries by key. -/
inductive Tree
  | leaf
  | node (l : Tree) (k : ℕ) (x : Entry) (r : Tree)
deriving Lean.ToExpr

def Tree.get : Tree → ℕ → Option Entry
  | .leaf, _ => none
  | .node l k x r, n => if n < k then l.get n else if n = k then some x else r.get n

def Tree.toList : Tree → List (ℕ × Entry)
  | .leaf => []
  | .node l k x r => l.toList ++ (k, x) :: r.toList

theorem Tree.get_mem (t : Tree) (n : ℕ) (x : Entry) (h : t.get n = some x) : (n, x) ∈ t.toList := by
  induction t with
  | leaf => cases h
  | node l k y r ihl ihr =>
    simp only [Tree.get] at h
    simp only [Tree.toList, List.mem_append, List.mem_cons]
    split_ifs at h with h1 h2
    · exact Or.inl (ihl h)
    · cases h; subst h2; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ihr h))

/-! The numbers of a stored tree are encoded: `enc c = c * 2^64 + c % p` with `p` the largest prime
below `2^64`.  The kernel hashes a numeral by its value modulo `2^64`, and the exact coefficients
are mostly multiples of large powers of two, so without the encoding almost all stored numerals hash
alike and checking a stored tree becomes quadratic.  Only the decoding `dec e = e / 2^64` enters
the proofs; nothing about the encoding needs to be proved, since every stored entry is checked
after decoding. -/

def enc (c : ℕ) : ℕ := c * 18446744073709551616 + c % 18446744073709551557
def dec (e : ℕ) : ℕ := e / 18446744073709551616

def encT (P : IncompletePoly2.P2) : IncompletePoly2.P2 := P.map (List.map enc)
def decT (P : IncompletePoly2.P2) : IncompletePoly2.P2 := P.map (List.map dec)

def encE (x : Entry) : Entry := ⟨enc x.N, x.U.map fun U => (encT U.1, enc U.2)⟩
def decE (x : Entry) : Entry := ⟨dec x.N, x.U.map fun U => (decT U.1, dec U.2)⟩

/-- The (decoded) entry of node `(v, L)`. -/
def lookup (t : Tree) (v L : ℕ) : Option Entry := if L < 32 then (t.get (v * 32 + L)).map decE else none

/-- Every entry of the tree represents `solve` on the classes `ws`. -/
def LevelRep (pp : Par) (ws : List Weight) (t : Tree) : Prop :=
  ∀ v L x, 0 < v → lookup t v L = some x → Rep pp ws v L x

/-- The check of one stored entry against the next level. -/
def chk (pp : Par) (ws : List Weight) (next : Tree) (p : ℕ × Entry) : Bool :=
  0 < p.1 / 32 && decide (nodeVal pp (lookup next) ws (p.1 / 32) (p.1 % 32) p.2.U.isSome = some (decE p.2))

theorem level_rep (pp : Par) (hL : 0 < pp.Lv) (ws : List Weight) (next t : Tree)
    (hnext : LevelRep pp ws.tail next) (hall : ∀ p ∈ t.toList, chk pp ws next p = true) :
    LevelRep pp ws t := by
  intro v L x hv hx
  unfold lookup at hx
  split_ifs at hx with hL32
  cases hy : t.get (v * 32 + L) with
  | none => rw [hy] at hx; cases hx
  | some y =>
  rw [hy, Option.map_some, Option.some.injEq] at hx
  subst hx
  have hc := hall _ (Tree.get_mem t _ y hy)
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  have e1 : (v * 32 + L) / 32 = v := by omega
  have e2 : (v * 32 + L) % 32 = L := by omega
  rw [e1, e2] at hc
  exact nodeVal_rep pp hL ws (lookup next) (fun v' L' z hv' hz => hnext v' L' z hv' hz) v L hv _ _ hc.2

theorem levelRep_leaf (pp : Par) (ws : List Weight) : LevelRep pp ws .leaf := by
  intro v L x _ h
  simp [lookup, Tree.get] at h

/-- **The chain.**  If every entry of every level checks against the next level, every level
represents `solve`. -/
theorem chain (pp : Par) (hL : 0 < pp.Lv) (cl : List Weight) (C : List Tree)
    (hok : ∀ d < C.length, ∀ p ∈ (C.getD d .leaf).toList, chk pp (cl.drop d) (C.getD (d + 1) .leaf) p = true) :
    ∀ d, LevelRep pp (cl.drop d) (C.getD d .leaf) := by
  have key : ∀ k d, C.length - d = k → LevelRep pp (cl.drop d) (C.getD d .leaf) := by
    intro k
    induction k with
    | zero =>
      intro d hd
      rw [IncompletePoly2.getD_ge _ _ _ (by omega)]
      exact levelRep_leaf pp _
    | succ k ih =>
      intro d hd
      refine level_rep pp hL _ _ _ ?_ (hok d (by omega))
      rw [List.tail_drop]
      exact ih (d + 1) (by omega)
  exact fun d => key _ d rfl

/-- The checks of one level in chunks of `c` entries: chunk `i` of the entry list. -/
def chunk {α : Type} (c i : ℕ) (xs : List α) : List α := (xs.drop (i * c)).take c

theorem all_of_chunks {α : Type} (P : α → Prop) (c n : ℕ) (xs : List α) (hn : xs.length ≤ n * c)
    (h : ∀ i < n, ∀ p ∈ chunk c i xs, P p) : ∀ p ∈ xs, P p := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hn; omega
    · exact h0
  refine h (j / c) (by
    by_contra hcon
    have : n * c ≤ j := le_trans (Nat.mul_le_mul_right c (Nat.le_of_not_lt hcon)) (Nat.div_mul_le_self j c)
    omega) _ ?_
  unfold chunk
  have h1 : j / c * c ≤ j := Nat.div_mul_le_self j c
  have h2 : j - j / c * c < c := by
    have := Nat.mod_lt j hc
    rw [Nat.mod_eq_sub_mul_div] at this
    rw [mul_comm]
    exact this
  rw [List.mem_iff_getElem]
  refine ⟨j - j / c * c, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]
    omega
  · simp only [List.getElem_take, List.getElem_drop]
    congr 1
    omega

/-! ### The generator -/

/-- The keys of the children of a node that are looked up (not granted). -/
def kidKeys (wt : Weight) (k : ℕ) : List ℕ :=
  let v := k / 32
  let L := k % 32
  if wt.w * L < v then []
  else (List.range (topN wt.w v L + 1)).filterMap fun m =>
    if v ≤ wt.w * m then none else some ((v - wt.w * m) * 32 + (L - m))

/-- Sort and remove repetitions. -/
def sortKeys (ks : List ℕ) : List ℕ :=
  ((ks.mergeSort (· ≤ ·)).foldr (fun k acc => match acc with
    | [] => [k]
    | a :: _ => if a = k then acc else k :: acc) [])

/-- The keys of every level, from the roots. -/
def levelKeys : List Weight → List ℕ → List (List ℕ)
  | [], ks => [ks]
  | wt :: rest, ks => ks :: levelKeys rest (sortKeys (ks.flatMap (kidKeys wt)))

/-- A balanced tree from a sorted list. -/
def build : ℕ → List (ℕ × Entry) → Tree
  | 0, _ => .leaf
  | f + 1, xs =>
    match xs with
    | [] => .leaf
    | _ =>
      let h := xs.length / 2
      match xs[h]? with
      | none => .leaf
      | some p => .node (build f (xs.take h)) p.1 p.2 (build f (xs.drop (h + 1)))

def buildAll (xs : List (ℕ × Entry)) : Tree := build xs.length xs

/-- One level of entries from the tree of the next level. -/
def levelOf (pp : Par) (ws : List Weight) (next : Tree) (keys want : List ℕ) : Tree :=
  buildAll (keys.filterMap fun k =>
    (nodeVal pp (lookup next) ws (k / 32) (k % 32) (want.contains k)).map fun x => (k, encE x))

/-- The scores of all levels, bottom-up. -/
def scoresUp (pp : Par) : List Weight → List (List ℕ) → List Tree
  | [], [ks] => [levelOf pp [] .leaf ks []]
  | wt :: rest, ks :: kss =>
    match scoresUp pp rest kss with
    | [] => []
    | t :: ts => levelOf pp (wt :: rest) t ks [] :: t :: ts
  | _, _ => []

/-- The keys whose polynomial is needed, top-down: the looked-up children of the needed nodes that
take the full enumeration (those for which `nodeVal` on score-only children has no table). -/
def wantDown (pp : Par) : List Weight → List Tree → List ℕ → List (List ℕ)
  | [], _, wn => [wn]
  | wt :: rest, _ :: ts, wn =>
    let next := ts.headD .leaf
    let full := wn.filter fun k => (nodeVal pp (lookup next) (wt :: rest) (k / 32) (k % 32) true).isNone
    wn :: wantDown pp rest ts (sortKeys (full.flatMap (kidKeys wt)))
  | _, _, wn => [wn]

/-- The polynomials of all levels, bottom-up. -/
def polysUp (pp : Par) : List Weight → List (List ℕ) → List (List ℕ) → List Tree
  | [], [ks], [wn] => [levelOf pp [] .leaf ks wn]
  | wt :: rest, ks :: kss, wn :: wns =>
    match polysUp pp rest kss wns with
    | [] => []
    | t :: ts => levelOf pp (wt :: rest) t ks wn :: t :: ts
  | _, _, _ => []

/-- A certificate for the classes `cl` from the root keys. -/
def gen (pp : Par) (cl : List Weight) (roots : List ℕ) : List Tree :=
  let keys := levelKeys cl (sortKeys roots)
  let sc := scoresUp pp cl keys
  let top := (sortKeys roots).filter fun k => match (sc.getD 0 .leaf).get k with
    | some x => dec x.N < Dn pp (k % 32)
    | none => false
  polysUp pp cl keys (wantDown pp cl sc top)

/-! ### The roots of the slots of a cut -/

/-- The slot roots of cut `b` at load `q`: every `(inner, i, p, penalty)` at which `marks` runs
`solve` (inner quarters only for `i < 4`), as `(classes, penalty, key)` with key `need * 32 + q`. -/
def roots (capf : ℕ → ℕ → ℕ → ℕ) (b q : ℕ) : List (List Weight × ℕ × ℕ) :=
  [3, 8, 15].flatMap fun pen => (List.range 4).flatMap fun i0 => (List.range (q + 2)).flatMap fun p =>
    ([false, true].filter fun inner => !inner || i0 + 1 < 4).filterMap fun inner =>
      let sh := shape capf inner (i0 + 1) (b + i0 + 1) q p
      if sh.2.1 ≤ 0 then none
      else some (classes inner (i0 + 1) sh.1 sh.2.2, pen, sh.2.1.toNat * 32 + q)

/-- The roots grouped by classes and penalty. -/
def combos (rs : List (List Weight × ℕ × ℕ)) : List (List Weight × ℕ × List ℕ) :=
  rs.foldl (fun acc r =>
    if acc.any (fun c => c.1 == r.1 && c.2.1 == r.2.1) then
      acc.map fun c => if c.1 == r.1 && c.2.1 == r.2.1 then (c.1, c.2.1, r.2.2 :: c.2.2) else c
    else acc ++ [(r.1, r.2.1, [r.2.2])]) []

/-- The demands at which the fractional rule is chosen, in a certificate. -/
def unitDemands (pp : Par) (cl : List Weight) (C : List Tree) : List ℕ :=
  (List.range cl.length).flatMap fun d =>
    ((C.getD d .leaf).toList.filter fun p =>
      match cl.drop d with
      | [] => false
      | wt :: rest =>
        let v := p.1 / 32
        let L := p.1 % 32
        let cn := cNum pp.pen (wt :: rest) v
        !(wt.w * L < v) && cn < K * v && cn * Dn pp L == dec p.2.N * (K * v)).map fun p => p.1 / 32

/-- The common multiple of the demands of a combination: a first pass with `lcm(1..512)`, then
the least common multiple of the demands at which the fractional rule was chosen. -/
def lvOf (pen : ℕ) (cl : List Weight) (rs : List ℕ) : ℕ :=
  let big := (List.range 512).foldl (fun a i => Nat.lcm a (i + 1)) 1
  let pp : Par := ⟨pen, big, 1⟩
  let sc := scoresUp pp cl (levelKeys cl (sortKeys rs))
  (unitDemands pp cl sc).foldl Nat.lcm 1

/-- The packing point of a combination: the least power of two above the coefficient bounds of
the root level. -/
def xOf (pen Lv : ℕ) (cl : List Weight) (rs : List ℕ) : ℕ :=
  let C := gen ⟨pen, Lv, 2⟩ cl rs
  let m := ((C.getD 0 .leaf).toList.map fun p => match (decE p.2).U with
    | some U => U.2
    | none => 0).foldl max 0
  2 ^ (Nat.log2 m + 1)

/-! ### Kernel declarations of a certificate -/

theorem all_chunk {α : Type} (P : α → Bool) (c i : ℕ) (xs : List α) (h : (chunk c i xs).all P = true) :
    ∀ p ∈ chunk c i xs, P p = true := fun p hp => List.all_eq_true.mp h p hp

open Lean Elab Command in
/-- `solve_cert pfx pp hL cl C [(c_0, n_0), …]` checks level `d` of the certificate `C` of the classes
`cl` in `n_d` chunks of `c_d` entries, one `decide +kernel` declaration per chunk (`pfx_d_i`), and
states `pfx_ok : ∀ d, LevelRep pp (cl.drop d) (C.getD d .leaf)`; `hL` proves `0 < pp.Lv`. -/
elab "solve_cert " pfx:ident pp:term:max hL:term:max cl:term:max C:term:max
    " [" lv:("(" num "," num ")"),* "]" : command => do
  let lvs : Array (Nat × Nat) := lv.getElems.map fun x =>
    (x.raw[1]!.isNatLit?.getD 0, x.raw[3]!.isNatLit?.getD 0)
  let nm (s : String) := mkIdent (pfx.getId.appendAfter s)
  let mut levelTacs : Array (TSyntax `tactic) := #[]
  for h : d in [0:lvs.size] do
    let (c, n) := lvs[d]
    for i in [0:n] do
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $(nm s!"_{d}_{i}") : (chunk $(quote c) $(quote i) (List.getD $C $(quote d) .leaf).toList).all
            (chk $pp (List.drop $(quote d) $cl) (List.getD $C $(quote (d + 1)) .leaf)) = true := by
          decide +kernel))
    let tacs ← (List.range n).toArray.mapM fun i => `(tactic| exact all_chunk _ _ _ _ $(nm s!"_{d}_{i}"))
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $(nm s!"_lv_{d}") : ∀ p ∈ (List.getD $C $(quote d) .leaf).toList,
          chk $pp (List.drop $(quote d) $cl) (List.getD $C $(quote (d + 1)) .leaf) p = true :=
        all_of_chunks _ $(quote c) $(quote n) _ (by decide +kernel) (fun i hi => by
          interval_cases i
          $[· $tacs:tactic]*)))
    levelTacs := levelTacs.push (← `(tactic| exact $(nm s!"_lv_{d}")))
  elabCommand (← `(set_option maxRecDepth 100000 in
    theorem $(nm "_len") : List.length $C = $(quote lvs.size) := by decide +kernel))
  elabCommand (← `(theorem $(nm "_ok") : ∀ d, LevelRep $pp (List.drop d $cl) (List.getD $C d .leaf) :=
    chain $pp $hL $cl $C (fun d hd => by
      rw [$(nm "_len"):ident] at hd
      interval_cases d
      $[· $levelTacs:tactic]*)))

#print axioms chain
#print axioms all_of_chunks

end Uniform2754.IncompleteSolveCert
