import Uniform2752RetainedFrontMenusAll
import Uniform2752InteriorBandSieveBoundAll
import Uniform2752RetainedFrontWalk

/-!
The sieve's extra part for evaluation. A column's bound in `extra_le` is a weighted
sum of `Mg` over column groups. Through the group keys of
`Uniform2752RetainedFrontMenus` it is a weighted sum over keys (`rhs_eq`, with the
weights of a tree `A` checked by `aggOK`), and the values of one key at all
`(i, h)`, `i ≤ 5`, pack in 48 fields, field `8 i + h` (`mxP_eq`). `extra_sum_le`
bounds the sum over `i ≤ MAXM` of the rounded extra terms of one column by a
literal, from the check `exChk`.
-/

namespace Uniform2752RetainedFrontExtra
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveChunk
open Uniform2752RetainedFrontWalk Uniform2752RetainedFrontMain Uniform2752RetainedFrontMenus

/-- The value of key `k` at `(i, h)`. -/
noncomputable def MK (q r i h k : Nat) : Nat :=
  if (keyT k).1 == i then (if i ≤ h then (mxOf q r i (keyT k).2).getD (h - i) 0 else 0) else 0

theorem Mg_MK (q r i h g : Nat) (hg : g < NG) :
    Mg q r caps29 i h (gL g) (gP g) = MK q r i h (kofT g) := by
  obtain ⟨h1, h2⟩ := grpOK_spec g (grp_ok g hg)
  unfold Mg MK
  rw [h1, h2]

/-- The column's keys with their weights. -/
noncomputable def xsOf (c : Nat) : List (Nat × Nat) :=
  (ChOf c).flatMap fun ch => ch.2.2.2.wl.map fun x => (kofT x.1, x.2)

/-- Groups in range, and `A` holds the weights by key. -/
noncomputable def aggOK (c : Nat) (A : AT) : Bool :=
  ((ChOf c).all fun ch => ch.2.2.2.wl.all fun x => decide (x.1 < NG)) && decide (A.zero.run (xsOf c) = some A)

theorem sum_flatMap_wl (F : Nat × Nat → Nat) : ∀ C : List Chunk,
    ((C.flatMap fun ch => ch.2.2.2.wl.map fun x => (kofT x.1, x.2)).map F).sum =
      (C.map fun ch => (ch.2.2.2.wl.map fun x => F (kofT x.1, x.2)).sum).sum
  | [] => rfl
  | ch :: C => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_wl F C, List.map_cons,
      List.sum_cons, List.map_map]
    rfl

theorem rhs_eq (q r i h c : Nat) (A : AT) (hA : aggOK c A = true) :
    ((ChOf c).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps29 i h (gL x.1) (gP x.1)).sum).sum =
      (A.wl.map fun y => y.2 * MK q r i h y.1).sum := by
  unfold aggOK at hA
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
  obtain ⟨hg, hrun⟩ := hA
  rw [← acc_sum (fun k => MK q r i h k) (xsOf c) A hrun]
  unfold xsOf
  rw [sum_flatMap_wl (fun y => y.2 * MK q r i h y.1)]
  refine congrArg List.sum (List.map_congr_left fun ch hch => ?_)
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  rw [Mg_MK q r i h x.1 (hg ch hch x hx)]

/-! ## Packing a key -/

def packL (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: L => a + 2 ^ w * packL w L

theorem packL_eq (w : Nat) : ∀ (L : List Nat) (n : Nat), L.length ≤ n → packL w L = packR w (fun t => L.getD t 0) n
  | [], n, _ => by simp only [packL, List.getD_nil]; exact (packR_zero w n).symm
  | a :: L, 0, h => absurd h (by simp)
  | a :: L, n + 1, h => by
    simp only [packL, packR]
    rw [packL_eq w L n (by simp at h; omega)]
    rfl

theorem getD_big (l : List Nat) (m : Nat) (h : l.length ≤ m) : l.getD m 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_take' (l : List Nat) (n m : Nat) (h : m < n) : (l.take n).getD m 0 = l.getD m 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

/-- A list of at most `8 - i` values at fields `9 i …`. -/
theorem pack_block (w i : Nat) (L : List Nat) (hi : i ≤ 5) (hlen : L.length ≤ 8 - i) :
    packR w (fun t => if 9 * i ≤ t then L.getD (t - 9 * i) 0 else 0) 48 = 2 ^ (w * (9 * i)) * packL w L := by
  have e := packR_append w (9 * i) (48 - 9 * i) (fun t => if 9 * i ≤ t then L.getD (t - 9 * i) 0 else 0)
  rw [show 9 * i + (48 - 9 * i) = 48 by omega] at e
  rw [e, packR_congr w (9 * i) _ (fun _ => 0) (fun t ht => by rw [if_neg (by omega)]), packR_zero, Nat.zero_add,
    packR_congr w (48 - 9 * i) _ (fun u => L.getD u 0) (fun u _ => by
      rw [if_pos (by omega), show 9 * i + u - 9 * i = u by omega]),
    ← packL_eq w L (48 - 9 * i) (by omega)]

/-- The values of key `k` at all `(i, h)`, `i ≤ 5`: field `8 i + h`. -/
noncomputable def mxP (w q r k : Nat) : Nat :=
  if (keyT k).1 ≤ 5 then
    2 ^ (w * (9 * (keyT k).1)) * packL w ((mxOf q r (keyT k).1 (keyT k).2).take (8 - (keyT k).1))
  else 0

theorem mxP_eq (w q r k : Nat) : mxP w q r k = packR w (fun t => MK q r (t / 8) (t % 8) k) 48 := by
  unfold mxP MK
  generalize (keyT k).1 = i
  generalize (keyT k).2 = menu
  by_cases h5 : i ≤ 5
  · rw [if_pos h5]
    have hlen : ((mxOf q r i menu).take (8 - i)).length ≤ 8 - i := List.length_take_le _ _
    rw [← pack_block w i _ h5 hlen]
    refine packR_congr w 48 _ _ fun t ht => ?_
    by_cases h1 : 9 * i ≤ t
    · rw [if_pos h1]
      by_cases h2 : t / 8 = i
      · have e1 : (i == t / 8) = true := by rw [beq_iff_eq]; exact h2.symm
        rw [if_pos e1, if_pos (by omega), getD_take' _ _ _ (by omega), h2,
          show t % 8 - i = t - 9 * i by omega]
      · have e1 : (i == t / 8) = false := by rw [beq_eq_false_iff_ne]; exact fun e => h2 e.symm
        rw [if_neg (by rw [e1]; exact Bool.false_ne_true), getD_big _ _ (by omega)]
    · rw [if_neg h1]
      by_cases e1 : (i == t / 8) = true
      · rw [if_pos e1, if_neg]
        rw [beq_iff_eq] at e1
        omega
      · rw [if_neg e1]
  · rw [if_neg h5]
    refine ((packR_congr w 48 _ (fun _ => 0) fun t ht => ?_).trans (packR_zero w 48)).symm
    have : (i == t / 8) = false := by rw [beq_eq_false_iff_ne]; omega
    rw [this]; rfl

/-! ## A column -/

/-- All `(i, h)` of one column, packed. -/
noncomputable def EXw (w q r : Nat) (A : AT) : Nat := (A.wl.map fun y => y.2 * mxP w q r y.1).sum

theorem EXw_eq (w q r : Nat) (A : AT) :
    EXw w q r A = packR w (fun t => (A.wl.map fun y => y.2 * MK q r (t / 8) (t % 8) y.1).sum) 48 := by
  unfold EXw
  rw [List.map_congr_left (fun y _ => by rw [mxP_eq, ← packR_mul]), packR_sum]

theorem EX_field (w q r : Nat) (A : AT) (hS : EXw 0 q r A < 2 ^ w) (i h : Nat) (hi : i ≤ 5) (hh : h < 8) :
    fieldAt w (EXw w q r A) (8 * i + h) = (A.wl.map fun y => y.2 * MK q r i h y.1).sum := by
  rw [EXw_eq] at hS ⊢
  rw [field 48 w _ (fun s hs => Nat.lt_of_le_of_lt (le_packR_zero 48 _ s hs) hS) (8 * i + h) (by omega),
    show (8 * i + h) / 8 = i by omega, show (8 * i + h) % 8 = h by omega]

/-- One column: the width-`0` sum fits, and the rounded extra terms summed over `i`
are at most entry `h` of `L`. -/
def exChk (S P : Nat) (L : List (Nat × Nat)) : Bool :=
  decide (S < 2 ^ 320) && (List.range 8).all fun h =>
    decide (((List.range (MAXM + 1)).map fun i => ceildiv (fieldAt 320 P (8 * i + h)) (FAR * NEAR * T ^ i)).sum ≤
      look h L)

theorem ceildiv_mono (a b d : Nat) (h : a ≤ b) : ceildiv a d ≤ ceildiv b d := by
  unfold ceildiv; exact Nat.div_le_div_right (by omega)

theorem sum_le_map' (f g : Nat → Nat) : ∀ l : List Nat, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (sum_le_map' f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem extra_sum_le (q r c : Nat) (A : AT) (hA : aggOK c A = true)
    (hle : ∀ i h, extraRef q r caps29 i h c ≤
      ((ChOf c).map fun ch => (ch.2.2.2.wl.map fun x => x.2 * Mg q r caps29 i h (gL x.1) (gP x.1)).sum).sum)
    (L : List (Nat × Nat)) (hc : exChk (EXw 0 q r A) (EXw 320 q r A) L = true) (h : Nat) (hh : h < 8) :
    ((List.range (MAXM + 1)).map fun i => ceildiv (extraRef q r caps29 i h c) (FAR * NEAR * T ^ i)).sum ≤ look h L := by
  unfold exChk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hS, hv⟩ := hc
  refine Nat.le_trans (sum_le_map' _ _ _ fun i hi => ?_) (hv h hh)
  have hi : i ≤ 5 := by have := List.mem_range.mp hi; unfold MAXM at this; omega
  apply ceildiv_mono
  rw [EX_field 320 q r A hS i h hi hh, ← rhs_eq q r i h c A hA]
  exact hle i h

/-- A column without chunks has no extra part. -/
theorem extra_empty (q r c : Nat) (hc : ChOf c = []) (caps : List Nat) (h : Nat) :
    ((List.range (MAXM + 1)).map fun i => ceildiv (extraRef q r caps i h c) (FAR * NEAR * T ^ i)).sum = 0 := by
  apply Uniform2752InteriorBandSieveBinsLookup.sum_map_zero
  intro i _
  have hle := Uniform2752InteriorBandSieveBound.extra_le ChOf gP gL pieces_cover c
    (fun ch hch => by rw [hc] at hch; exact absurd hch List.not_mem_nil) q r caps i h
  rw [hc] at hle
  simp only [List.map_nil, List.sum_nil, Nat.le_zero] at hle
  rw [hle]
  unfold ceildiv
  have : 0 < FAR * NEAR * T ^ i := Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.pow_pos (by decide))
  rw [Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

end Uniform2752RetainedFrontExtra
