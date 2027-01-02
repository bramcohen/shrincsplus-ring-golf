import Top2752Scan
import Alias29TreeFold
import Alias29TreeDouble

/-!
# The node of a scan query, read off its header

Statement and proofs; built by the lead before landing.

New module. `scanNode q` reads the header words of a one-block query `q` and returns the heap
node whose scan call `q` is, or `none`. Word 1 must be 0 (the tree index: the scan calls are in
tree 0), and word 0 decides:

* tag 0, layer 3, kind 1 (a leaf call): the leaf `tipOfIdx idx1`, for `idx1 < 412`, where
  `tipOfIdx` inverts `leafOf` (`tipOfIdx_leafOf`);
* tag 0, layer 3, kind 2 (a join call): the join `idx1 + 2 ^ (8 - idx2)`, for `idx2 ≤ 8` and
  `idx1 < 2 ^ (8 - idx2)`;
* anything else: `none`.

Facts.

* `scanNode_tipQuery`: `scanNode (tipQuery j n t) = some j` for every leaf `412 ≤ j < 824`.
* `scanNode_joinQuery`: `scanNode (joinQuery j a b) = some j` for every join `1 ≤ j < 412`.
* `scanNode_wireF`, `scanNode_wireFold` (kind 0) and `scanNode_wirePrf` (tag 1, the coefficient
  PRF): `none`, for all arguments.
* `scanNode_wireFoldLeaf`: a WOTS leaf query of any tree other than tree 0 (`tree % 2^64 ≠ 0`)
  gives `none`.
* `scanNode_range`: a node read off a header is in `1 ≤ j < 824`.
* `tipQuery_inj`: on leaves and nonces below 128, `tipQuery j n t` determines `j`, `n` and `t`.
* `joinQuery_inj`: on joins, `joinQuery j a b` determines `j`, `a` and `b`.
* `tipQuery_ne_joinQuery`: a leaf call is never a join call.

Nothing here is tied to the image beyond the definitions of `Top2752Scan` and the packet
constructors (`wireCircuit`, `packHdr0`).
-/

namespace Alias29.U2752.Top
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (unpackWord mkQuery query_word)
open Alias29.Images.FieldTree (Node packHdr0 wireCircuit nodesPayloadWord hiMaskOf nodeLo0 nodeLo1
  nodeHiBit wirePrf wireF wireFold wireFoldLeaf)
set_option autoImplicit false

/-! ### Words and header fields -/

/-- Word `w` (64 bits) of a query. -/
def qword (q : Query) (w : Nat) : BitVec 64 := unpackWord q.2 w

/-- The header word as a number. -/
def hdrNat (q : Query) : Nat := (qword q 0).toNat

/-- The leaf whose `leafOf` is `i`. -/
def tipOfIdx (i : Nat) : Nat := if i < 312 then i + 512 else i + 100

/-- The node named by header fields tag, kind, layer, idx1, idx2. -/
def classify (tag kind layer i1 i2 : Nat) : Option Nat :=
  if tag = 0 ∧ layer = 3 then
    if kind = 1 then (if i1 < 412 then some (tipOfIdx i1) else none)
    else if kind = 2 then
      (if i2 ≤ 8 ∧ i1 < 2 ^ (8 - i2) then some (i1 + 2 ^ (8 - i2)) else none)
    else none
  else none

/-- The scan node of a query, read off its header; `none` if it is not a scan call. -/
def scanNode (q : Query) : Option Nat :=
  if q.1 = 0 ∧ qword q 1 = 0 then
    classify (hdrNat q % 256) (hdrNat q / 256 % 16) (hdrNat q / 4096 % 16)
      (hdrNat q / 65536 % 4096) (hdrNat q / 268435456 % 32)
  else none

theorem packHdr0_toNat (tag kind layer idx1 idx2 step hm : Nat) :
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat =
      tag % 256 + kind % 16 * 256 + layer % 16 * 4096 + idx1 % 4096 * 65536 +
        idx2 % 32 * 268435456 + step % 128 * 8589934592 + hm % 16777216 * 1099511627776 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  norm_num only
  omega

theorem packHdr0_fields (tag kind layer idx1 idx2 step hm : Nat) :
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat % 256 = tag % 256 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 256 % 16 = kind % 16 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 4096 % 16 = layer % 16 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 65536 % 4096 = idx1 % 4096 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 268435456 % 32 = idx2 % 32 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 8589934592 % 128 = step % 128 ∧
    (packHdr0 tag kind layer idx1 idx2 step hm).toNat / 1099511627776 % 16777216 =
      hm % 16777216 := by
  rw [packHdr0_toNat]
  omega

theorem wireCircuit_fst (kind layer w1 i1 i2 st : Nat) (nodes : List Node) :
    (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes).1 = 0 := rfl

theorem qword_wireCircuit_zero (kind layer w1 i1 i2 st : Nat) (nodes : List Node) :
    qword (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes) 0 =
      packHdr0 0 kind layer i1 i2 st (hiMaskOf nodes) := by
  unfold qword wireCircuit
  rw [query_word 1 (by decide) _ (by decide : 0 < 8 * 1)]
  simp

theorem qword_wireCircuit_one (kind layer w1 i1 i2 st : Nat) (nodes : List Node) :
    qword (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes) 1 = BitVec.ofNat 64 w1 := by
  unfold qword wireCircuit
  rw [query_word 1 (by decide) _ (by decide : 1 < 8 * 1)]
  simp

theorem qword_wireCircuit_payload (kind layer w1 i1 i2 st : Nat) (nodes : List Node) {k : Nat}
    (hk : k + 2 < 8) :
    qword (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes) (k + 2) =
      nodesPayloadWord nodes k := by
  unfold qword wireCircuit
  rw [query_word 1 (by decide) _ (by omega : k + 2 < 8 * 1)]
  simp

theorem scanNode_wireCircuit (kind layer w1 i1 i2 st : Nat) (nodes : List Node) :
    scanNode (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes) =
      if BitVec.ofNat 64 w1 = 0 then classify 0 (kind % 16) (layer % 16) (i1 % 4096) (i2 % 32)
      else none := by
  unfold scanNode hdrNat
  rw [wireCircuit_fst, qword_wireCircuit_one, qword_wireCircuit_zero]
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := packHdr0_fields 0 kind layer i1 i2 st (hiMaskOf nodes)
  rw [h0, h1, h2, h3, h4]
  simp only [true_and]

/-- Word 1 nonzero: not a scan call. -/
theorem scanNode_wireCircuit_word1 (kind layer w1 i1 i2 st : Nat) (nodes : List Node)
    (hw : w1 % 2 ^ 64 ≠ 0) : scanNode (wireCircuit 1 (by decide) kind layer w1 i1 i2 st nodes) = none := by
  rw [scanNode_wireCircuit, if_neg]
  intro he
  apply hw
  have := congrArg BitVec.toNat he
  simpa using this

/-! ### The heap nodes of the scan calls -/

theorem leafOf_lt {j : Nat} (h1 : 412 ≤ j) (h2 : j < 824) : leafOf j < 412 := by
  unfold leafOf; split <;> omega

theorem tipOfIdx_leafOf {j : Nat} (h1 : 412 ≤ j) (h2 : j < 824) : tipOfIdx (leafOf j) = j := by
  unfold tipOfIdx leafOf; split <;> split <;> omega

theorem leafOf_inj {j j' : Nat} (h1 : 412 ≤ j) (h2 : j < 824) (h1' : 412 ≤ j') (h2' : j' < 824)
    (e : leafOf j = leafOf j') : j = j' := by
  rw [← tipOfIdx_leafOf h1 h2, ← tipOfIdx_leafOf h1' h2', e]

theorem scanNode_tipQuery {j : Nat} (h1 : 412 ≤ j) (h2 : j < 824) (n : Nat)
    (t : Node × Node × Node) : scanNode (tipQuery j n t) = some j := by
  unfold tipQuery
  rw [scanNode_wireCircuit, if_pos (show BitVec.ofNat 64 0 = 0 from rfl)]
  have hl := leafOf_lt h1 h2
  simp [classify, Nat.mod_eq_of_lt (by omega : leafOf j < 4096), hl, tipOfIdx_leafOf h1 h2]

theorem log2_facts {j : Nat} (h1 : 1 ≤ j) (h2 : j < 412) :
    2 ^ Nat.log2 j ≤ j ∧ j < 2 * 2 ^ Nat.log2 j ∧ Nat.log2 j ≤ 8 := by
  have hne : j ≠ 0 := by omega
  refine ⟨Nat.log2_self_le hne, ?_, ?_⟩
  · have := Nat.lt_log2_self (n := j)
    rw [pow_succ] at this
    omega
  · have : Nat.log2 j < 9 := (Nat.log2_lt hne).mpr (by omega)
    omega

theorem scanNode_joinQuery {j : Nat} (h1 : 1 ≤ j) (h2 : j < 412) (a b : Node) :
    scanNode (joinQuery j a b) = some j := by
  unfold joinQuery
  rw [scanNode_wireCircuit, if_pos (show BitVec.ofNat 64 0 = 0 from rfl)]
  obtain ⟨l1, l2, l3⟩ := log2_facts h1 h2
  generalize Nat.log2 j = d at l1 l2 l3
  have hp : 2 ^ d ≤ 256 := by
    calc 2 ^ d ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) l3
      _ = 256 := by norm_num
  have e8 : 8 - (8 - d) = d := by omega
  simp only [classify, Nat.mod_eq_of_lt (by omega : j - 2 ^ d < 4096),
    Nat.mod_eq_of_lt (by omega : 8 - d < 32), e8]
  simp only [true_and, Nat.reduceMod, if_true, if_neg (by decide : (2 : Nat) ≠ 1)]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

theorem scanNode_wireF (layer tree leaf chain step : Nat) (nd : Node) :
    scanNode (wireF layer tree leaf chain step nd) = none := by
  unfold wireF
  rw [scanNode_wireCircuit]
  split <;> simp [classify, Alias29.Images.FieldTree.KIND_F_HT]

theorem scanNode_wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) :
    scanNode (wireFold l tree lf c st x t) = none := by
  unfold wireFold
  rw [scanNode_wireCircuit]
  split <;> simp [classify, Alias29.Images.FieldTree.KIND_F_HT]

/-- A WOTS leaf query of a tree other than tree 0 is not a scan call. -/
theorem scanNode_wireFoldLeaf (l tree lf : Nat) (es : List Node) (h : tree % 2 ^ 64 ≠ 0) :
    scanNode (wireFoldLeaf l tree lf es) = none := by
  unfold wireFoldLeaf
  exact scanNode_wireCircuit_word1 _ _ _ _ _ _ _ h

theorem wirePrf_fst (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) :
    (wirePrf isBgs layer word1 idx1 idx2 skSeed).1 = 0 := rfl

theorem qword_wirePrf_zero (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) :
    qword (wirePrf isBgs layer word1 idx1 idx2 skSeed) 0 =
      packHdr0 Alias29.Images.FieldTree.TAG_PRF (if isBgs then 1 else 0) layer idx1 idx2 0 0 := by
  unfold qword wirePrf
  rw [query_word 1 (by decide) _ (by decide : 0 < 8 * 1)]
  simp

theorem scanNode_wirePrf (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) :
    scanNode (wirePrf isBgs layer word1 idx1 idx2 skSeed) = none := by
  unfold scanNode hdrNat
  split
  · rw [qword_wirePrf_zero, (packHdr0_fields _ _ _ _ _ _ _).1]
    simp [classify, Alias29.Images.FieldTree.TAG_PRF]
  · rfl

theorem scanNode_range {q : Query} {j : Nat} (e : scanNode q = some j) : 1 ≤ j ∧ j < 824 := by
  unfold scanNode at e
  split at e
  · unfold classify at e
    split at e
    · split at e
      · split at e
        · cases e; unfold tipOfIdx; split <;> omega
        · cases e
      · split at e
        · split at e
          · rename_i _ _ _ hc
            cases e
            refine ⟨by have := Nat.one_le_two_pow (n := 8 - hdrNat q / 268435456 % 32); omega, ?_⟩
            have hp : 2 ^ (8 - hdrNat q / 268435456 % 32) ≤ 2 ^ 8 :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have : (2 : Nat) ^ 8 = 256 := by norm_num
            omega
          · cases e
        · cases e
    · cases e
  · cases e

/-! ### Injectivity -/

theorem nodeHiBit_le (x : Node) : nodeHiBit x ≤ 1 := by
  unfold nodeHiBit; split <;> omega

/-- A node is determined by its two low words and its top bit. -/
theorem node_ext {x y : Node} (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y)
    (h2 : nodeHiBit x = nodeHiBit y) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have e0 := congrArg BitVec.toNat h0
  have e1 := congrArg BitVec.toNat h1
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at e0 e1
  have hb : ∀ z : Node, nodeHiBit z = z.toNat / 2 ^ 128 := by
    intro z
    have hz := z.isLt
    unfold nodeHiBit
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have : z.toNat / 2 ^ 128 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc z.toNat < 2 ^ 129 := hz
        _ = 2 * 2 ^ 128 := by norm_num
    by_cases hh : z.toNat / 2 ^ 128 % 2 = 1
    · rw [if_pos (by simpa using hh)]; omega
    · rw [if_neg (by simpa using hh)]; omega
  rw [hb, hb] at h2
  have hx := x.isLt
  have hy := y.isLt
  norm_num only at e0 e1 h2 hx hy ⊢
  omega

theorem hiMaskOf_three (a b c : Node) :
    hiMaskOf [a, b, c] = nodeHiBit a + nodeHiBit b * 2 + nodeHiBit c * 4 := by
  simp [hiMaskOf, List.zipIdx_cons, List.foldl]

theorem hiMaskOf_two (a b : Node) : hiMaskOf [a, b] = nodeHiBit a + nodeHiBit b * 2 := by
  simp [hiMaskOf, List.zipIdx_cons, List.foldl]

theorem qword_congr {q q' : Query} (e : q = q') (w : Nat) : qword q w = qword q' w := by rw [e]

theorem tipQuery_inj {j j' n n' : Nat} {t t' : Node × Node × Node}
    (h1 : 412 ≤ j) (h2 : j < 824) (h1' : 412 ≤ j') (h2' : j' < 824) (hn : n < 128)
    (hn' : n' < 128) (e : tipQuery j n t = tipQuery j' n' t') : j = j' ∧ n = n' ∧ t = t' := by
  have ej : j = j' := by
    have := congrArg scanNode e
    rw [scanNode_tipQuery h1 h2, scanNode_tipQuery h1' h2'] at this
    exact Option.some.inj this
  subst ej
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  unfold tipQuery at e
  dsimp only at e
  have w0 := congrArg BitVec.toNat (qword_congr e 0)
  rw [qword_wireCircuit_zero, qword_wireCircuit_zero, hiMaskOf_three, hiMaskOf_three] at w0
  obtain ⟨-, -, -, -, -, s1, m1⟩ := packHdr0_fields 0 1 3 (leafOf j) 0 n
    (nodeHiBit a + nodeHiBit b * 2 + nodeHiBit c * 4)
  obtain ⟨-, -, -, -, -, s2, m2⟩ := packHdr0_fields 0 1 3 (leafOf j) 0 n'
    (nodeHiBit a' + nodeHiBit b' * 2 + nodeHiBit c' * 4)
  rw [w0] at s1 m1
  have ba := nodeHiBit_le a; have bb := nodeHiBit_le b; have bc := nodeHiBit_le c
  have ba' := nodeHiBit_le a'; have bb' := nodeHiBit_le b'; have bc' := nodeHiBit_le c'
  have pw : ∀ k, k + 2 < 8 → nodesPayloadWord [a, b, c] k = nodesPayloadWord [a', b', c'] k := by
    intro k hk
    have := qword_congr e (k + 2)
    rwa [qword_wireCircuit_payload _ _ _ _ _ _ _ hk, qword_wireCircuit_payload _ _ _ _ _ _ _ hk]
      at this
  have p0 := pw 0 (by decide); have p1 := pw 1 (by decide); have p2 := pw 2 (by decide)
  have p3 := pw 3 (by decide); have p4 := pw 4 (by decide); have p5 := pw 5 (by decide)
  simp only [nodesPayloadWord] at p0 p1 p2 p3 p4 p5
  norm_num at p0 p1 p2 p3 p4 p5
  refine ⟨rfl, by omega, ?_⟩
  have ha : nodeHiBit a = nodeHiBit a' := by omega
  have hb : nodeHiBit b = nodeHiBit b' := by omega
  have hc : nodeHiBit c = nodeHiBit c' := by omega
  rw [node_ext p0 p1 ha, node_ext p2 p3 hb, node_ext p4 p5 hc]

theorem joinQuery_inj {j j' : Nat} {a b a' b' : Node} (h1 : 1 ≤ j) (h2 : j < 412)
    (h1' : 1 ≤ j') (h2' : j' < 412) (e : joinQuery j a b = joinQuery j' a' b') :
    j = j' ∧ a = a' ∧ b = b' := by
  have ej : j = j' := by
    have := congrArg scanNode e
    rw [scanNode_joinQuery h1 h2, scanNode_joinQuery h1' h2'] at this
    exact Option.some.inj this
  subst ej
  unfold joinQuery at e
  have w0 := congrArg BitVec.toNat (qword_congr e 0)
  rw [qword_wireCircuit_zero, qword_wireCircuit_zero, hiMaskOf_two, hiMaskOf_two] at w0
  obtain ⟨-, -, -, -, -, -, m1⟩ :=
    packHdr0_fields 0 2 3 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 (nodeHiBit a + nodeHiBit b * 2)
  obtain ⟨-, -, -, -, -, -, m2⟩ :=
    packHdr0_fields 0 2 3 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 (nodeHiBit a' + nodeHiBit b' * 2)
  rw [w0] at m1
  have ba := nodeHiBit_le a; have bb := nodeHiBit_le b
  have ba' := nodeHiBit_le a'; have bb' := nodeHiBit_le b'
  have pw : ∀ k, k + 2 < 8 → nodesPayloadWord [a, b] k = nodesPayloadWord [a', b'] k := by
    intro k hk
    have := qword_congr e (k + 2)
    rwa [qword_wireCircuit_payload _ _ _ _ _ _ _ hk, qword_wireCircuit_payload _ _ _ _ _ _ _ hk]
      at this
  have p0 := pw 0 (by decide); have p1 := pw 1 (by decide); have p2 := pw 2 (by decide)
  have p3 := pw 3 (by decide)
  simp only [nodesPayloadWord] at p0 p1 p2 p3
  norm_num at p0 p1 p2 p3
  refine ⟨rfl, ?_, ?_⟩
  · exact node_ext p0 p1 (by omega)
  · exact node_ext p2 p3 (by omega)

theorem tipQuery_ne_joinQuery (j n : Nat) (t : Node × Node × Node) (j' : Nat) (a b : Node) :
    tipQuery j n t ≠ joinQuery j' a b := by
  intro e
  unfold tipQuery joinQuery at e
  have w0 := congrArg BitVec.toNat (qword_congr e 0)
  rw [qword_wireCircuit_zero, qword_wireCircuit_zero] at w0
  have k1 := (packHdr0_fields 0 1 3 (leafOf j) 0 n (hiMaskOf [t.1, t.2.1, t.2.2])).2.1
  have k2 := (packHdr0_fields 0 2 3 (j' - 2 ^ Nat.log2 j') (8 - Nat.log2 j') 0
    (hiMaskOf [a, b])).2.1
  rw [w0] at k1
  omega

end Alias29.U2752.Top
