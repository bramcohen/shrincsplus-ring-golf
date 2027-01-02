import Mathlib.Tactic.Eval
import Uniform2752FrontMenu
import Uniform2752FrontRoute
import Uniform2752RetainedFrontMain

/-! Rate-independent grouped menu collector over `FrontRoute.scatter` (`RetainedTablesFront2752` §3.2).
Uses tail-recursive `scatterTR` and `mergeRows` so kernel reduction of `computeMenuShard` runs in
bounded stack depth, and provides scoped `FastLit` (`ToExpr Int` + `ToExpr Nat`) for `eval%`. -/

namespace Uniform2752RetainedFrontMenuBridge
open Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveUpperRef
open Uniform2752FrontMenu
open Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveProfileA
open Uniform2752RetainedFrontMain (caps29)
set_option autoImplicit false

namespace FastLit
open Lean

scoped instance (priority := high) intToExpr : ToExpr Int where
  toTypeExpr := .const ``Int []
  toExpr i := match i with
    | .ofNat n => mkApp (.const ``Int.ofNat []) (mkRawNatLit n)
    | .negSucc n => mkApp (.const ``Int.negSucc []) (mkRawNatLit n)

scoped instance (priority := high) natToExpr : ToExpr Nat where
  toTypeExpr := .const ``Nat []
  toExpr n := mkRawNatLit n

end FastLit

def scatterTR {α β : Type} (n : Nat) :
    List (Nat × α × β) → List (Nat × α × β) → List (Nat × α × β) →
      List (Nat × α × β) × List (Nat × α × β)
  | [], a, b => (a.reverse, b.reverse)
  | e :: es, a, b =>
    if e.1.testBit n then scatterTR n es (e :: a) b
    else scatterTR n es a (e :: b)

theorem scatterTR_loop {α β : Type} (n : Nat) :
    ∀ (es a b : List (Nat × α × β)),
      scatterTR n es a b = (a.reverse ++ (scatter n es).1, b.reverse ++ (scatter n es).2)
  | [], a, b => by simp [scatterTR, scatter]
  | e :: es, a, b => by
    rw [scatterTR, scatter]
    cases h : e.1.testBit n
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [scatterTR_loop n es a (e :: b), List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp only [h, ↓reduceIte]
      rw [scatterTR_loop n es (e :: a) b, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem scatterTR_eq {α β : Type} (n : Nat) (es : List (Nat × α × β)) :
    scatterTR n es [] [] = scatter n es := by
  rw [scatterTR_loop]
  simp

def mergeRows : List Row → List Row → List Row
  | [], acc => acc
  | x :: xs, acc => mergeRows xs (addRow x acc)

theorem mergeRows_total (f : Menu → Nat) :
    ∀ (A B : List Row), total f (mergeRows A B) = total f A + total f B
  | [], B => by simp [mergeRows, total]
  | x :: xs, B => by
    rw [mergeRows, mergeRows_total f xs (addRow x B), add_total]
    simp only [total, List.map_cons, List.sum_cons]
    omega

def keyCode (k : BinKey) : Nat :=
  (k.1 ++ [69] ++ k.2.1).foldl (fun x d => 71 * x + d + 1) 0

def rawMenu (caps : List Nat) (E : List (BinKey × Profile)) (k : BinKey) : Menu :=
  dedup (((E.filter fun e => e.1 == k).map Prod.snd).map fun x =>
    (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))

def leafMenu (caps : List Nat) (m : Nat) (E : List (BinKey × Profile)) : List Row :=
  mergeRows (((keysOf E).filter fun k => k.2.1.length == m).map fun k =>
    (rawMenu caps E k, k.2.2.2.2 * k.2.2.1)) []

theorem leafMenu_total (q r : Nat) (caps : List Nat) (m h : Nat) (hmh : m ≤ h)
    (E : List (BinKey × Profile)) :
    total (value q r m (h - m)) (leafMenu caps m E) =
      bucketSum E (rawG q r caps m h) := by
  unfold leafMenu bucketSum
  rw [mergeRows_total]
  have hnil : total (value q r m (h - m)) [] = 0 := rfl
  rw [hnil, Nat.add_zero]
  unfold total
  rw [List.map_map, sum_filter_eq]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_def, rawG, value, if_pos hmh]
  by_cases hk : (k.2.1.length == m) = true
  · rw [if_pos hk, if_pos hk]
    unfold rawMenu
    rw [mxOf_congr q r m _ _ (fun x => mem_dedup x _) (h - m)]
  · rw [if_neg hk, if_neg hk]

def routedMenu (caps : List Nat) (m : Nat) :
    Nat → List (Nat × BinKey × Profile) → List Row
  | 0, es => leafMenu caps m (es.map Prod.snd)
  | _ + 1, [] => []
  | n + 1, e :: es =>
    let out := scatterTR n (e :: es) [] []
    mergeRows (routedMenu caps m n out.1) (routedMenu caps m n out.2)

theorem routedMenu_total (q r : Nat) (caps : List Nat) (m h : Nat) (hmh : m ≤ h) :
    ∀ (n : Nat) (es : List (Nat × BinKey × Profile)),
      total (value q r m (h - m)) (routedMenu caps m n es) =
        routed (rawG q r caps m h) n es
  | 0, es => by
    rw [routedMenu, routed, leafMenu_total q r caps m h hmh]
  | _ + 1, [] => rfl
  | n + 1, e :: es => by
    simp only [routedMenu, routed, scatterTR_eq]
    rw [mergeRows_total,
      routedMenu_total q r caps m h hmh n (scatter n (e :: es)).1,
      routedMenu_total q r caps m h hmh n (scatter n (e :: es)).2]

theorem extraRef_eq_routedMenu (q r : Nat) (caps : List Nat) (m h col : Nat) :
    extraRef q r caps m h col =
      if m ≤ h then
        total (value q r m (h - m))
          (routedMenu caps m 14 ((stream col).map (tag keyCode)))
      else 0 := by
  by_cases hmh : m ≤ h
  · rw [if_pos hmh, routedMenu_total q r caps m h hmh 14, ← extra_routed keyCode 14 q r caps m h col]
  · simp only [extraRef, if_neg hmh]
    generalize List.filter _ binKeys = L
    induction L with
    | nil => rfl
    | cons _ L ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_add]

def streamFrom (cands : List (List Nat)) (col : Nat) : List (BinKey × Profile) :=
  (cands.filter fun p => colOfA arcsL p == col).flatMap emit

def computeMenuCol (cands : List (List Nat)) (col : Nat) : List (List Row) :=
  let tagged := (streamFrom cands col).map (tag keyCode)
  (List.range 6).map fun m => routedMenu caps29 m 14 tagged

def computeMenuShard (c0 len : Nat) : List (List (List Row)) :=
  let cands := candidates
  (List.range' c0 len).map (computeMenuCol cands)

def addScaledVec (w : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + w * b) :: addScaledVec w as bs

theorem addScaledVec_length (w : Nat) :
    ∀ (A B : List Nat), (addScaledVec w A B).length = A.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => by simp [addScaledVec, addScaledVec_length w as bs]

theorem addScaledVec_getD_lt (w : Nat) :
    ∀ (A B : List Nat) (l : Nat), l < A.length →
      (addScaledVec w A B).getD l 0 = A.getD l 0 + w * B.getD l 0
  | [], _, _, hl => absurd hl (Nat.not_lt_zero _)
  | a :: as, [], l, _ => by
    have hz : ([] : List Nat).getD l 0 = 0 := by simp [List.getD_eq_getElem?_getD]
    rw [addScaledVec, hz, Nat.mul_zero, Nat.add_zero]
  | a :: as, b :: bs, 0, _ => rfl
  | a :: as, b :: bs, l + 1, hl => by
    simp only [addScaledVec, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    simpa only [List.getD_eq_getElem?_getD] using
      addScaledVec_getD_lt w as bs l (Nat.lt_of_succ_lt_succ hl)

def totalVec (q r m : Nat) (rows : List Row) : List Nat :=
  rows.foldl (fun acc row => addScaledVec row.2 acc (mxOf q r m row.1))
    (List.replicate (CUT + 1 - m) 0)

theorem totalVec_loop (q r m l : Nat) (hl : l < CUT + 1 - m) :
    ∀ (rows : List Row) (acc : List Nat), acc.length = CUT + 1 - m →
      (rows.foldl (fun acc row => addScaledVec row.2 acc (mxOf q r m row.1)) acc).getD l 0 =
        acc.getD l 0 + total (value q r m l) rows
  | [], acc, _ => by simp [total]
  | row :: rows, acc, hacc => by
    have hlen : (addScaledVec row.2 acc (mxOf q r m row.1)).length = CUT + 1 - m := by
      rw [addScaledVec_length, hacc]
    rw [List.foldl_cons, totalVec_loop q r m l hl rows _ hlen,
      addScaledVec_getD_lt row.2 acc (mxOf q r m row.1) l (by omega)]
    simp only [total, value, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem totalVec_getD (q r m l : Nat) (rows : List Row) (hl : l < CUT + 1 - m) :
    (totalVec q r m rows).getD l 0 = total (value q r m l) rows := by
  unfold totalVec
  rw [totalVec_loop q r m l hl rows _ (List.length_replicate ..)]
  have hz : (List.replicate (CUT + 1 - m) 0).getD l 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hl]
    rfl
  rw [hz, Nat.zero_add]

#print axioms scatterTR_eq
#print axioms mergeRows_total
#print axioms extraRef_eq_routedMenu
#print axioms totalVec_getD

end Uniform2752RetainedFrontMenuBridge
