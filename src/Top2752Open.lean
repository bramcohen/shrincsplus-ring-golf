import Top2752ScanValid
import Wire2752Sig

/-!
# Opening an HT3 leaf from the retained top (first pass)

Status: proves leaf openings from a first-pass pair and the HT3 path moduli; not shown: openings after recovery, or any tie to the image (first pass tied to the reference tool by hand only).

Statement.

* Leaf `lf < 412` sits at heap node `heapOf lf` (`512 + lf` for `lf < 312`, else `100 + lf`;
  `leafOf (heapOf lf) = lf`). Its route from the root is `bitsOf (heapOf lf)` (top bit first);
  the first bit picks the top child (`false`: left), the rest is followed inside it.
* `Tree.route t bits` returns the climb steps, lowest first (`ClimbStep`: join `j`, whether the
  current node is the right input, the current node `cur` and its sibling `sib`), and the leaf
  reached (heap node, nonce, value). `rebuild h x steps` hashes the climb from `x`.
* `route_rebuild`: for a valid tree, rebuilding from the leaf value gives the tree's value.
  `route_agree`: at every step `cur` and `sib` agree modulo the join's modulus.
  `route_js`: the step joins are the shape's nodes along the route.
* `open3 o lf` opens leaf `lf` from a picked pair `o = (a, b)`; `open3_ok` (for `o` from
  `firstPass` on the triples `T` under `h`): the leaf reached is `heapOf lf` with nonce
  `n < 5` and value `merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default)))`; rebuilding
  gives the chosen top child; the other top child is `topSib`, and the two agree modulo `2^19`;
  the step joins are `ancestors (heapOf lf)` (the heap nodes from the leaf's parent up to node 2
  or 3); every `cur`, `sib` and `topSib` is below `131 * 2^120`.
* `ht3_moduli`: for the profile `k` whose HT3 short bit is that of `lf` (`312 ≤ lf`), the join
  moduli of the steps after the first are the last `7 - b` path moduli `pathMod k i`,
  `i = 29 + b, …, 35`. So the first step's sibling is the leaf sibling (wire field 143) and the
  others are the HT3 path entries; `ht3_steps`: there are `8 - b` steps.
* Wire fields from an opening: `leafField` (field 143, the leaf sibling's quotient by 55304, with
  `leafCarry` its remainder, the carry offered to HT2), `pathField` (path entries, from
  `Wire2752Sig`), `topField` (field 139, from `Top2752Retained`), `nonceField` (field 137) and
  `tipField` / `lastTipField` (fields 112-133: `disclosed m c d`, the mark `width c - 1 - d` of
  chain `c` for digit `d`; `disclosed_small` bounds it for any `d`, the subtraction being
  truncated), each landing in its `Sig2752` type.

What is tied to the image, by hand: the heap numbering and the carry 55304 follow
docs/HypertreeImage2752.md, docs/VerifierImage2752.md and `tools/check_signer_2752.py`
(`check_retained_marks`: mark index `width - 1 - digit`). This module covers the first pass
only; no machine proof.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf InMerkle)
open Alias29.U2752.Wire (pathMod leafW leafH leafNonceR)
set_option autoImplicit false

def heapOf (lf : Nat) : Nat := if lf < 312 then 512 + lf else 100 + lf

/-- Route bits of heap node `j` from the root, top first (the leading 1 dropped). -/
def bitsOf (j : Nat) : List Bool :=
  (List.range (Nat.log2 j)).reverse.map fun k => (j >>> k) % 2 = 1

/-- Heap nodes from the parent of `j` up to depth 1, lowest first. -/
def ancestors (j : Nat) : List Nat := (List.range (Nat.log2 j - 1)).map fun k => j >>> (k + 1)

structure ClimbStep where
  j : Nat
  right : Bool
  cur : Node
  sib : Node

def Tree.route : Tree → List Bool → List ClimbStep × Option (Nat × Nat × Node)
  | .low v j n, [] => ([], some (j, n, v))
  | .low _ _ _, _ :: _ => ([], none)
  | .up _ _ _ _, [] => ([], none)
  | .up _ j l r, b :: bs =>
    let c := if b then r else l
    let p := c.route bs
    (p.1 ++ [⟨j, b, c.val, (if b then l else r).val⟩], p.2)

def rebuild (h : Hash) (x : Node) : List ClimbStep → Node
  | [] => x
  | s :: ss =>
    rebuild h (merkleNodeOf (h (joinQuery s.j (if s.right then s.sib else x)
      (if s.right then x else s.sib)))) ss

def Shape.route : Shape → List Bool → Option (List Nat × Nat)
  | .tip j, [] => some ([], j)
  | .tip _, _ :: _ => none
  | .join _ _ _, [] => none
  | .join j l r, b :: bs =>
    ((if b then r else l).route bs).map fun p => (p.1 ++ [j], p.2)

variable (h : Hash) (T : List (Node × Node × Node))

theorem rebuild_append (x : Node) (xs : List ClimbStep) (s : ClimbStep) :
    rebuild h x (xs ++ [s]) = merkleNodeOf (h (joinQuery s.j
      (if s.right then s.sib else rebuild h x xs) (if s.right then rebuild h x xs else s.sib))) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih _

theorem route_facts : ∀ (S : Shape) (t : Tree) (bits : List Bool) {j n : Nat} {v : Node},
    Tree.Valid h T S t → (t.route bits).2 = some (j, n, v) →
    rebuild h v (t.route bits).1 = t.val ∧
    (∀ s ∈ (t.route bits).1,
      s.cur.toNat % 2^120 % modulus s.j = s.sib.toNat % 2^120 % modulus s.j) ∧
    S.route bits = some ((t.route bits).1.map ClimbStep.j, j) ∧
    n < 5 ∧ v = merkleNodeOf (h (tipQuery j n (T.getD (leafOf j) default)))
  | .tip j0, .low v0 j' n0, [], j, n, v, hv, e => by
    obtain ⟨rfl, hn, hv0⟩ := hv
    simp only [Tree.route, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨rfl, fun _ hs => absurd hs List.not_mem_nil, rfl, hn, hv0⟩
  | .tip _, .low _ _ _, _ :: _, _, _, _, _, e => by simp [Tree.route] at e
  | .tip _, .up _ _ _ _, _, _, _, _, hv, _ => absurd hv (by simp [Tree.Valid])
  | .join _ _ _, .low _ _ _, _, _, _, _, hv, _ => absurd hv (by simp [Tree.Valid])
  | .join _ _ _, .up _ _ _ _, [], _, _, _, _, e => by simp [Tree.route] at e
  | .join j0 sl sr, .up v0 j' l r, b :: bs, j, n, v, hv, e => by
    obtain ⟨rfl, ag, hv0, vl, vr⟩ := hv
    cases b with
    | false =>
      have ih := route_facts sl l bs vl e
      refine ⟨?_, ?_, ?_, ih.2.2.2⟩
      · show rebuild h v ((l.route bs).1 ++ _) = v0
        rw [rebuild_append, ih.1, hv0]
        rfl
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact ih.2.1 s hs
        · rw [List.mem_singleton.mp hs]
          exact beq_iff_eq.mp ag
      · show (sl.route bs).map _ = _
        rw [ih.2.2.1]
        simp [Tree.route]
    | true =>
      have ih := route_facts sr r bs vr e
      refine ⟨?_, ?_, ?_, ih.2.2.2⟩
      · show rebuild h v ((r.route bs).1 ++ _) = v0
        rw [rebuild_append, ih.1, hv0]
        rfl
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact ih.2.1 s hs
        · rw [List.mem_singleton.mp hs]
          exact (beq_iff_eq.mp ag).symm
      · show (sr.route bs).map _ = _
        rw [ih.2.2.1]
        simp [Tree.route]

/-- A valid tree follows its shape's route to the same leaf. -/
theorem route_reach : ∀ (S : Shape) (t : Tree) (bits : List Bool) {js : List Nat} {j : Nat},
    Tree.Valid h T S t → S.route bits = some (js, j) → ∃ n v, (t.route bits).2 = some (j, n, v)
  | .tip j0, .low v0 j' n0, [], js, j, hv, e => by
    obtain ⟨rfl, _, _⟩ := hv
    simp only [Shape.route, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact ⟨n0, v0, rfl⟩
  | .tip _, _, _ :: _, _, _, _, e => by simp [Shape.route] at e
  | .tip _, .up _ _ _ _, [], _, _, hv, _ => absurd hv (by simp [Tree.Valid])
  | .join _ _ _, _, [], _, _, _, e => by simp [Shape.route] at e
  | .join _ _ _, .low _ _ _, _ :: _, _, _, hv, _ => absurd hv (by simp [Tree.Valid])
  | .join j0 sl sr, .up v0 j' l r, b :: bs, js, j, hv, e => by
    obtain ⟨_, _, _, vl, vr⟩ := hv
    cases b with
    | false =>
      simp only [Shape.route, if_neg Bool.false_ne_true, Option.map_eq_some_iff] at e
      obtain ⟨⟨js', j''⟩, e1, e2⟩ := e
      simp only [Prod.mk.injEq] at e2
      obtain ⟨_, rfl⟩ := e2
      exact route_reach sl l bs vl e1
    | true =>
      simp only [Shape.route, Option.map_eq_some_iff] at e
      obtain ⟨⟨js', j''⟩, e1, e2⟩ := e
      simp only [Prod.mk.injEq] at e2
      obtain ⟨_, rfl⟩ := e2
      exact route_reach sr r bs vr e1

/-- The route facts for every value of the tree are small. -/
theorem route_small : ∀ (S : Shape) (t : Tree) (bits : List Bool),
    Tree.Valid h T S t → InMerkle t.val ∧ ∀ s ∈ (t.route bits).1, InMerkle s.cur ∧ InMerkle s.sib
  | .tip _, .low v _ _, bits, hv => by
    obtain ⟨_, _, rfl⟩ := hv
    refine ⟨Alias29.Images.FieldTree.inMerkle_merkleNodeOf _, ?_⟩
    cases bits <;> exact fun _ hs => absurd hs List.not_mem_nil
  | .tip _, .up _ _ _ _, _, hv => absurd hv (by simp [Tree.Valid])
  | .join _ _ _, .low _ _ _, _, hv => absurd hv (by simp [Tree.Valid])
  | .join _ sl sr, .up v _ l r, bits, hv => by
    obtain ⟨_, _, rfl, vl, vr⟩ := hv
    refine ⟨Alias29.Images.FieldTree.inMerkle_merkleNodeOf _, ?_⟩
    cases bits with
    | nil => exact fun _ hs => absurd hs List.not_mem_nil
    | cons b bs =>
      have sl' := route_small sl l bs vl
      have sr' := route_small sr r bs vr
      intro s hs
      cases b with
      | false =>
        rcases List.mem_append.mp hs with hs | hs
        · exact sl'.2 s hs
        · rw [List.mem_singleton.mp hs]; exact ⟨sl'.1, sr'.1⟩
      | true =>
        rcases List.mem_append.mp hs with hs | hs
        · exact sr'.2 s hs
        · rw [List.mem_singleton.mp hs]; exact ⟨sr'.1, sl'.1⟩

/-! ### The concrete heap -/

/-- Route of leaf `lf` inside the chosen top child, and which child. -/
def rest (lf : Nat) : List Bool := (bitsOf (heapOf lf)).tail
def side (lf : Nat) : Bool := (bitsOf (heapOf lf)).headD false

theorem heap_routes : ∀ lf : Fin 412,
    (if side lf.val then rootShapes.2 else rootShapes.1).route (rest lf.val) =
      some (ancestors (heapOf lf.val), heapOf lf.val) ∧
    leafOf (heapOf lf.val) = lf.val ∧ (side lf.val = decide (256 ≤ lf.val)) := by
  decide +kernel

/-- The short HT3 bit of a leaf. -/
def short3 (lf : Nat) : Nat := if 312 ≤ lf then 1 else 0

theorem ht3_moduli : ∀ k : Fin 4, ∀ lf : Fin 412, k.val / 2 = short3 lf.val →
    (ancestors (heapOf lf.val)).length = 8 - short3 lf.val ∧
    ∀ i : Fin 36, 29 + short3 lf.val ≤ i.val →
      modulus ((ancestors (heapOf lf.val)).getD (i.val - 28 - short3 lf.val) 0) = pathMod k i := by
  decide +kernel

/-! ### Opening -/

structure Open3 where
  steps : List ClimbStep
  leaf : Option (Nat × Nat × Node)
  top : Node
  topSib : Node

def open3 (o : Tree × Tree) (lf : Nat) : Open3 :=
  let c := if side lf then o.2 else o.1
  let r := c.route (rest lf)
  ⟨r.1, r.2, c.val, (if side lf then o.1 else o.2).val⟩

theorem open3_ok {a b : Tree} (e : evalWithAnswerFn h (firstPass T) = .picked a b)
    (lf : Nat) (hlf : lf < 412) :
    ∃ n v, (open3 (a, b) lf).leaf = some (heapOf lf, n, v) ∧
      n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
      rebuild h v (open3 (a, b) lf).steps = (open3 (a, b) lf).top ∧
      (open3 (a, b) lf).top.toNat % 2^120 % 2^19 = (open3 (a, b) lf).topSib.toNat % 2^120 % 2^19 ∧
      (open3 (a, b) lf).steps.map ClimbStep.j = ancestors (heapOf lf) ∧
      (∀ s ∈ (open3 (a, b) lf).steps,
        s.cur.toNat % 2^120 % modulus s.j = s.sib.toNat % 2^120 % modulus s.j ∧
        InMerkle s.cur ∧ InMerkle s.sib) ∧
      InMerkle (open3 (a, b) lf).top ∧ InMerkle (open3 (a, b) lf).topSib := by
  obtain ⟨va, vb, ag⟩ := firstPass_valid h T e
  obtain ⟨hr, hleaf, _⟩ := heap_routes ⟨lf, hlf⟩
  have m : modulus 1 = 2^19 := rfl
  have agr : a.val.toNat % 2^120 % 2^19 = b.val.toNat % 2^120 % 2^19 := by
    unfold agree at ag; rw [m] at ag; exact beq_iff_eq.mp ag
  have key : ∀ (S : Shape) (c : Tree), Tree.Valid h T S c →
      S.route (rest lf) = some (ancestors (heapOf lf), heapOf lf) →
      ∃ n v, (c.route (rest lf)).2 = some (heapOf lf, n, v) ∧
        n < 5 ∧ v = merkleNodeOf (h (tipQuery (heapOf lf) n (T.getD lf default))) ∧
        rebuild h v (c.route (rest lf)).1 = c.val ∧
        (c.route (rest lf)).1.map ClimbStep.j = ancestors (heapOf lf) ∧
        ∀ s ∈ (c.route (rest lf)).1,
          s.cur.toNat % 2^120 % modulus s.j = s.sib.toNat % 2^120 % modulus s.j ∧
          InMerkle s.cur ∧ InMerkle s.sib := by
    intro S c vc hS
    obtain ⟨n, v, hc⟩ := route_reach h T S c (rest lf) vc hS
    obtain ⟨rb, ra, rs, hn, hv⟩ := route_facts h T S c (rest lf) vc hc
    rw [hS] at rs
    have js : ancestors (heapOf lf) = (c.route (rest lf)).1.map ClimbStep.j :=
      (Prod.mk.inj (Option.some.inj rs)).1
    have sm := route_small h T S c (rest lf) vc
    refine ⟨n, v, hc, hn, ?_, rb, js.symm, fun s hs => ⟨ra s hs, sm.2 s hs⟩⟩
    rw [hv, hleaf]
  have sa := route_small h T _ a [] va
  have sb := route_small h T _ b [] vb
  unfold open3
  cases hs : side lf with
  | false =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ a va hr
    exact ⟨n, v, k0, k1, k2, k3, agr, k4, k5, sa.1, sb.1⟩
  | true =>
    rw [hs] at hr
    obtain ⟨n, v, k0, k1, k2, k3, k4, k5⟩ := key _ b vb hr
    exact ⟨n, v, k0, k1, k2, k3, agr.symm, k4, k5, sb.1, sa.1⟩

/-! ### Wire fields -/

/-- Wire field 143: the HT3 leaf sibling's quotient by its carry 55304. -/
def leafField (x : Node) (hx : InMerkle x) : Fin (2^(leafW 3) * leafH 3) :=
  ⟨x.toNat / 55304, by
    have e : 2^(leafW 3) * leafH 3 = 2^101 * 1242 := rfl
    rw [e]
    refine (Nat.div_lt_iff_lt_mul (by decide)).mpr (lt_of_lt_of_le hx ?_)
    decide⟩

/-- The carry offered to HT2: the leaf sibling's remainder by 55304. -/
def leafCarry (x : Node) : Nat := x.toNat % 55304

theorem leaf_split (x : Node) (hx : InMerkle x) :
    x.toNat = leafCarry x + 55304 * (leafField x hx).val := (Nat.mod_add_div _ _).symm

/-- Wire field 137: the HT3 leaf nonce. -/
def nonceField (n : Nat) (hn : n < 5) : Fin (leafNonceR 3) := ⟨n, hn⟩

/-- Wire fields 112-132: the disclosed mark of HT3 chain `c` (`c < 21`). -/
def tipField (x : Node) (hx : x.toNat < 131 * 2^121) : Fin (2^121 * 131) :=
  ⟨x.toNat, by rw [Nat.mul_comm]; exact hx⟩

/-- Wire field 133: the disclosed mark of HT3 chain 21. -/
def lastTipField (x : Node) (hx : x.toNat < 131 * 2^121) : Fin (2^120 * 262) :=
  ⟨x.toNat, by have e : 2^120 * 262 = 131 * 2^121 := by decide
               rw [e]; exact hx⟩

/-- The mark that the signer discloses for chain `c` with digit `d`. -/
def disclosed (m : Leaf) (c d : Nat) : Node := (m.getD c []).getD (width c - 1 - d) 0

theorem disclosed_small {m : Leaf}
    (hm : m.length = 22 ∧ ∀ c < 22, (m.getD c []).length = width c ∧ Small (m.getD c []))
    (c d : Nat) (hc : c < 22) : (disclosed m c d).toNat < 131 * 2^121 := by
  obtain ⟨len, sm⟩ := hm.2 c hc
  have hi : width c - 1 - d < (m.getD c []).length := by
    rw [len]; unfold width; split <;> omega
  unfold disclosed
  rw [List.getD_eq_getElem _ _ hi]
  exact sm _ (List.getElem_mem hi)

end Alias29.U2752.Top
