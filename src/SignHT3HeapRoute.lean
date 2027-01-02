import Uniform2752VisitHT3Open
import SignHT3Path

/-! Interpret the selected subtrees at the saved HT3 heap. Match a
top-first route to the successive heap indices visited by the signer. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 route tipOf bitsBelow route_top)
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

/-- Each saved Merkle label occupies two limbs. The ideal node type
also accommodates wider chain marks, so state the Merkle bound. -/
structure Label (s : MachineState) (i : ℕ) (x : Node) : Prop where
  bound : x.toNat < 131 * 2^120
  read : value (s.getMem (ptr i)) (s.getMem (ptr i + 8)) = x.toNat

/-- A local representation at one heap entry. Offset 16 holds two
32-bit child pointers internally and a nonce at the tips. -/
def Placed (s : MachineState) (i : ℕ) : VT → Prop
  | .low x n => Label s i x ∧ 412 ≤ i ∧ i < 824 ∧ n < 5 ∧
      (extractWord32 (s.getMem (ptr i + 16)) 0).toNat = n
  | .up x a b => Label s i x ∧ 2 ≤ i ∧ i < 412 ∧
      (extractWord32 (s.getMem (ptr i + 16)) 0).zeroExtend 64 = ptr (2*i) ∧
      (extractWord32 (s.getMem (ptr i + 16)) 1).zeroExtend 64 = ptr (2*i+1) ∧
      Placed s (2*i) a ∧ Placed s (2*i+1) b

structure Copied (s : MachineState) (c : VT × VT) : Prop where
  left : Placed s 2 c.1
  right : Placed s 3 c.2

variable {s : MachineState} {i r j : ℕ} {v : VT} {c : VT × VT}

theorem Placed.label (h : Placed s i v) : Label s i v.val := by
  cases v <;> rw [Placed] at h <;> exact h.1

private theorem Copied.entry (h : Copied s c) (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
    ∃ v, Placed s i v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases two : i = 2
    · subst i; exact ⟨_, h.left⟩
    by_cases three : i = 3
    · subst i; exact ⟨_, h.right⟩
    obtain ⟨v, e⟩ := ih (i/2) (by omega) (by omega) (by omega)
    cases v with
    | low x n => rw [Placed] at e; have := e.2.1; omega
    | up x a b =>
      rw [Placed] at e
      obtain ⟨_, _, _, _, _, l, r⟩ := e
      rcases show 2 * (i/2) = i ∨ 2 * (i/2) + 1 = i by omega with left | right
      · exact ⟨a, left ▸ l⟩
      · exact ⟨b, right ▸ r⟩

theorem Copied.children (h : Copied s c) : Children s := by
  intro i lo hi
  obtain ⟨v, e⟩ := h.entry i lo (by omega)
  cases v with
  | low x n => rw [Placed] at e; have := e.2.1; omega
  | up x a b =>
    rw [Placed] at e
    exact ⟨e.2.2.2.1, e.2.2.2.2.1⟩

def trail (r j : ℕ) := (List.range j).reverse.map (leaf r).testBit

theorem route_eq (hr : r < 412) :
    route r = ((leaf r).testBit (top r), trail r (top r)) := by
  have tip : tipOf r = leaf r := by unfold tipOf leaf; split <;> omega
  have depth : (leaf r).log2 = top r + 1 := by
    rw [Nat.log2_eq_iff (by have := leaf_bounds hr; omega)]
    unfold leaf top
    split <;> norm_num <;> omega
  rw [route, bitsBelow, tip, depth, List.range_succ, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons]
  rfl

theorem root_index (hr : r < 412) :
    node r (top r) = if r < 256 then 2 else 3 := by
  unfold node top leaf
  split_ifs <;> omega

/-- The list is indexed from the leaf upwards, in the reverse of the
order in which the signer follows the pointers. -/
structure Path (s : MachineState) (r j : ℕ) (p : List Node × ℕ) : Prop where
  length : p.1.length = j
  read : ∀ k, k < j → Label s (sibling r k) (p.1.getD k 0)
  small : p.2 < 5
  nonce : (nonceValue s r).toNat = p.2

private theorem Path.push {p : List Node × ℕ} {x : Node}
    (h : Path s r j p) (last : Label s (sibling r j) x) :
    Path s r (j+1) (p.1 ++ [x], p.2) := by
  refine ⟨by simp [h.length], ?_, h.small, h.nonce⟩
  intro k hk
  by_cases eq : k = j
  · subst k
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_right
      (show p.1.length ≤ j from le_of_eq h.length), h.length, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some] using last
  · have lt : k < p.1.length := by rw [h.length]; omega
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt] using
      h.read k (by omega)

private theorem turn {a b : VT} (l : Placed s (2 * node r (j+1)) a)
    (h : Placed s (2 * node r (j+1)+1) b) :
    let right := (leaf r).testBit j
    Placed s (node r j) (if right then b else a) ∧
      Label s (sibling r j) (if right then a else b).val := by
  have split := node_split r j
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change let right := decide (node r j % 2 = 1)
         Placed s (node r j) (if right then b else a) ∧
           Label s (sibling r j) (if right then a else b).val
  by_cases even : node r j % 2 = 0
  · simp only [even, Nat.zero_ne_one, decide_false, Bool.false_eq_true, if_false,
      sibling, if_true]
    exact ⟨(show left r j = node r j by omega) ▸ l, h.label⟩
  · have odd : node r j % 2 = 1 := by omega
    simp only [odd, decide_true, if_true, sibling, Nat.one_ne_zero, if_false]
    exact ⟨(show left r j + 1 = node r j by omega) ▸ h, l.label⟩

theorem Placed.path (hr : r < 412) (hj : j ≤ top r) (h : Placed s (node r j) v) :
    Path s r j (v.path (trail r j)) := by
  induction j generalizing v with
  | zero =>
    rw [node, pow_zero, Nat.div_one] at h
    cases v with
    | low x n =>
      rw [Placed] at h
      obtain ⟨_, _, _, small, nonce⟩ := h
      refine ⟨rfl, fun _ hk => False.elim (by omega), small, ?_⟩
      rw [nonceValue, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide)]
      exact nonce
    | up x a b =>
      rw [Placed] at h
      exact False.elim ((not_lt.mpr (leaf_bounds hr).1) h.2.2.1)
  | succ j ih =>
    cases v with
    | low x n =>
      rw [Placed] at h
      exact False.elim ((not_lt.mpr h.2.1) ((node_bounds hr hj).2.2 (by omega)))
    | up x a b =>
      rw [Placed] at h
      obtain ⟨_, _, _, _, _, l, right⟩ := h
      obtain ⟨next, peer⟩ := turn l right
      rw [trail, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, VT.path]
      exact (ih (by omega) next).push peer

end Alias29.U2752.Signer.Scan.HT3.Opening
