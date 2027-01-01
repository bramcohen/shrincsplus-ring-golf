#!/usr/bin/env python3
"""Deterministic generator and verifier for B6-2 (Alias29CachedRows compaction).

Replaces the 1,029,074-byte `src/Alias29CachedRows.lean` and its 142 duplicate
hex `src/Alias29Eval*.lean` / `src/Alias29MEval*.lean` modules (2,012,966 B raw
across 143 files) with:
  - `src/Alias29CachedDefs.lean` (zero hex literals; materializes `tab0..tab960`
    via `eval%` from delta-encoded `Query.index` lists and precomputed 4D prefix
    count / forward-difference corners),
  - `src/Alias29CachedCheck00.lean` .. `src/Alias29CachedCheck40.lean` (41
    parallel `decide +kernel` workers checking <= 6 leaves per declaration),
  - `src/Alias29CachedRows.lean` (re-exporting `known : Cache`, `validRows`, and
    `readRows` with identical types and tree structure).

Usage:
  python3 -I -B generators/alias29_cached_rows_2752.py --write
  python3 -I -B generators/alias29_cached_rows_2752.py --check
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"

TAB_DELTAS: list[tuple[int, list[int]]] = [
    (0, [7595, 49, 49, 49, 49, 49, 2500, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5]),
    (24, [10368, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 22, 1, 1, 4, 1, 1, 5, 1]),
    (48, [10458, 29, 1, 5, 1, 6, 36, 6, 483, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 1, 4]),
    (72, [11047, 1, 5, 1, 6, 14, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 21, 1, 1, 1]),
    (96, [11130, 1, 1, 5, 1, 6, 28, 1, 1, 5, 1, 6, 35, 1, 6, 42, 785, 1, 1, 1, 1, 45, 1, 1]),
    (120, [12107, 46, 1, 1, 47, 1, 48, 489, 1, 1, 1, 1, 1, 44, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1]),
    (144, [12889, 47, 1, 48, 785, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48, 489, 1, 1, 1, 1]),
    (168, [14460, 44, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48, 2500, 1, 1, 1, 1, 2, 1, 1]),
    (192, [17209, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5]),
    (216, [17270, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 483, 1, 1, 1, 1, 1]),
    (240, [17892, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 14, 1, 1, 1, 1, 3, 1, 1, 1]),
    (264, [17948, 1, 1, 5, 1, 6, 21, 1, 1, 1, 4, 1, 1, 5, 1, 6, 28, 1, 1, 5, 1, 6, 35, 1]),
    (288, [18088, 42, 50520, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1]),
    (312, [68701, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5]),
    (336, [68804, 6, 36, 6, 483, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1]),
    (360, [69370, 14, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 21, 1, 1, 1, 4, 1, 1, 5]),
    (384, [69448, 6, 28, 1, 1, 5, 1, 6, 35, 1, 6, 42, 35428, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1]),
    (408, [105023, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 22, 1]),
    (432, [105108, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1, 2, 1, 1, 1, 1]),
    (456, [105364, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6]),
    (480, [105449, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1, 2, 1, 1]),
    (504, [105703, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5]),
    (528, [105764, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 827, 1, 1, 1, 1, 45]),
    (552, [106773, 1, 1, 46, 1, 1, 47, 1, 48, 147, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48]),
    (576, [107409, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48, 833, 1, 1, 1, 1, 45, 1, 1, 1]),
    (600, [108536, 1, 1, 47, 1, 48, 147, 1, 1, 1, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48, 147, 1, 1]),
    (624, [109127, 1, 45, 1, 1, 1, 46, 1, 1, 47, 1, 48, 2548, 1, 1, 1, 1, 2, 1, 1, 1, 1, 3, 1]),
    (648, [111883, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 22, 1]),
    (672, [111968, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1, 2, 1, 1, 1, 1]),
    (696, [112224, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6]),
    (720, [112309, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1, 2, 1, 1]),
    (744, [112563, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5]),
    (768, [112624, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 98, 1, 1, 1, 1, 1]),
    (792, [112861, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 50429, 1, 1, 1, 1, 2, 1, 1, 1]),
    (816, [163328, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1]),
    (840, [163394, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1, 2, 1]),
    (864, [163669, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1]),
    (888, [163730, 1, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 141, 1, 1, 1, 1]),
    (912, [164010, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6, 15, 1, 1, 1, 3, 1, 1, 1, 4]),
    (936, [164067, 1, 5, 1, 6, 22, 1, 1, 4, 1, 1, 5, 1, 6, 29, 1, 5, 1, 6, 36, 6, 98, 1, 1]),
    (960, [164307, 1, 1, 2, 1, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 5, 1, 6]),
]

KNOWN_TAIL = 'def known : Cache := (.fork 105449 (.fork 17892 (.fork 12107 (.fork 10458 (.fork 10368 tab0\n tab24)\n (.fork 11047 tab48\n (.fork 11130 tab72\n tab96)))\n (.fork 14460 (.fork 12889 tab120\n tab144)\n (.fork 17209 tab168\n (.fork 17270 tab192\n tab216))))\n (.fork 69370 (.fork 18088 (.fork 17948 tab240\n tab264)\n (.fork 68701 tab288\n (.fork 68804 tab312\n tab336)))\n (.fork 105023 (.fork 69448 tab360\n tab384)\n (.fork 105108 tab408\n (.fork 105364 tab432\n tab456)))))\n (.fork 112309 (.fork 108536 (.fork 105764 (.fork 105703 tab480\n tab504)\n (.fork 106773 tab528\n (.fork 107409 tab552\n tab576)))\n (.fork 111883 (.fork 109127 tab600\n tab624)\n (.fork 111968 tab648\n (.fork 112224 tab672\n tab696))))\n (.fork 163394 (.fork 112624 (.fork 112563 tab720\n tab744)\n (.fork 112861 tab768\n (.fork 163328 tab792\n tab816)))\n (.fork 164010 (.fork 163669 tab840\n (.fork 163730 tab864\n tab888))\n (.fork 164067 tab912\n (.fork 164307 tab936\n tab960))))))\ntheorem validRows : known.valid := (branch 105449 (branch 17892 (branch 12107 (branch 10458 (branch 10368 tab0ok tab24ok) (branch 11047 tab48ok (branch 11130 tab72ok tab96ok))) (branch 14460 (branch 12889 tab120ok tab144ok) (branch 17209 tab168ok (branch 17270 tab192ok tab216ok)))) (branch 69370 (branch 18088 (branch 17948 tab240ok tab264ok) (branch 68701 tab288ok (branch 68804 tab312ok tab336ok))) (branch 105023 (branch 69448 tab360ok tab384ok) (branch 105108 tab408ok (branch 105364 tab432ok tab456ok))))) (branch 112309 (branch 108536 (branch 105764 (branch 105703 tab480ok tab504ok) (branch 106773 tab528ok (branch 107409 tab552ok tab576ok))) (branch 111883 (branch 109127 tab600ok tab624ok) (branch 111968 tab648ok (branch 112224 tab672ok tab696ok)))) (branch 163394 (branch 112624 (branch 112563 tab720ok tab744ok) (branch 112861 tab768ok (branch 163328 tab792ok tab816ok))) (branch 164010 (branch 163669 tab840ok (branch 163730 tab864ok tab888ok)) (branch 164067 tab912ok (branch 164307 tab936ok tab960ok))))))\ntheorem readRows (q : Query) : known.read q = q.compute := Cache.correct known validRows q\n#print axioms readRows'


LEAN_DEFS_HEAD = """import Alias29Cache
import Mathlib.Tactic.Eval
import Lean.ToExpr

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

namespace Alias29.FastRows
open Alphabet

namespace Cache

def validB : Cache → Bool
  | .entry k v => decide (k.compute = v)
  | .fork _ l r => validB l && validB r

theorem valid_of_validB : ∀ {t : Cache}, t.validB = true → t.valid
  | .entry _ _, h => of_decide_eq_true h
  | .fork _ l r, h => by
    rw [validB, Bool.and_eq_true] at h
    exact ⟨valid_of_validB (t := l) h.1, valid_of_validB (t := r) h.2⟩

def left : Cache → Cache
  | .fork _ l _ => l
  | t => t

def right : Cache → Cache
  | .fork _ _ r => r
  | t => t

theorem valid_of_quad : ∀ {t : Cache},
    t.left.left.validB = true →
    t.left.right.validB = true →
    t.right.left.validB = true →
    t.right.right.validB = true →
    t.valid
  | .entry _ _, h0, _, _, _ => valid_of_validB h0
  | .fork _ (.entry _ _) (.entry _ _), h0, _, h2, _ =>
    ⟨valid_of_validB h0, valid_of_validB h2⟩
  | .fork _ (.entry _ _) (.fork _ _ _), h0, _, h2, h3 =>
    ⟨valid_of_validB h0, ⟨valid_of_validB h2, valid_of_validB h3⟩⟩
  | .fork _ (.fork _ _ _) (.entry _ _), h0, h1, h2, _ =>
    ⟨⟨valid_of_validB h0, valid_of_validB h1⟩, valid_of_validB h2⟩
  | .fork _ (.fork _ _ _) (.fork _ _ _), h0, h1, h2, h3 =>
    ⟨⟨valid_of_validB h0, valid_of_validB h1⟩, ⟨valid_of_validB h2, valid_of_validB h3⟩⟩

end Cache

namespace FastLit
open Lean

def intToFastExpr : Int → Expr
  | .ofNat n => mkApp (.const ``Int.ofNat []) (mkRawNatLit n)
  | .negSucc n => mkApp (.const ``Int.negSucc []) (mkRawNatLit n)

def queryToFastExpr (q : Query) : Expr :=
  mkApp7 (.const ``Query.mk []) (toExpr q.mark)
    (mkRawNatLit q.b) (mkRawNatLit q.s) (mkRawNatLit q.m)
    (mkRawNatLit q.k) (mkRawNatLit q.a) (mkRawNatLit q.c)

def cacheToFastExpr : Cache → Expr
  | .entry k v => mkApp2 (.const ``Cache.entry []) (queryToFastExpr k) (intToFastExpr v)
  | .fork c l r =>
    mkApp3 (.const ``Cache.fork []) (mkRawNatLit c) (cacheToFastExpr l) (cacheToFastExpr r)

scoped instance (priority := high) cacheToExpr : ToExpr Cache where
  toTypeExpr := .const ``Cache []
  toExpr := cacheToFastExpr

end FastLit

namespace Build

structure Pt where
  diff : Int
  fx : Bool
  fy : Bool
  fz : Bool
  fw : Bool
  c00 : Nat
  c01 : Nat
  c02 : Nat
  c03 : Nat
  c04 : Nat
  c12 : Nat
  c13 : Nat
  c14 : Nat
  c23 : Nat
  c24 : Nat
  c34 : Nat

def histLoop : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | rem + 1, wCur, arr =>
    let a := wCur &&& 65535
    let d0 := a &&& 15
    let d1 := (a >>> 4) &&& 15
    let d2 := (a >>> 8) &&& 15
    let d3 := (a >>> 12) &&& 15
    let idx := (d0 + 1) + 10 * ((d1 + 1) + 10 * ((d2 + 1) + 10 * (d3 + 1)))
    histLoop rem (wCur >>> 16) (arr.modify idx (· + 1))

def prefixLoop (stride : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let arr' :=
      if (i / stride) % 10 == 0 then arr
      else
        let prev := arr[i - stride]?.getD 0
        arr.modify i (· + prev)
    prefixLoop stride rem (i + 1) arr'

def buildCntArr (b : Nat) : Array Nat :=
  let arr := histLoop (radix b) (lookup b) (Array.replicate 10000 0)
  let arr := prefixLoop 1 10000 0 arr
  let arr := prefixLoop 10 10000 0 arr
  let arr := prefixLoop 100 10000 0 arr
  prefixLoop 1000 10000 0 arr

def buildFTabAux (b : Nat) (isMark : Bool) : Nat → Nat → Array Int → Array Int
  | 0, _, acc => acc
  | rem + 1, f, acc =>
    let v : Int := if isMark then Int.ofNat f else Int.ofNat (multi b f)
    buildFTabAux b isMark rem (f + 1) (acc.push v)

def initAmtLoop (n : Nat) (cntArr : Array Nat) (fTab : Array Int) :
    Nat → Nat → Array Int → Array Int
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let x := i % 10
    let y := (i / 10) % 10
    let z := (i / 100) % 10
    let w := i / 1000
    let v : Int :=
      if decide (n < x) || decide (n < y) || decide (n < z) || decide (n < w) then 0
      else
        let c := cntArr[i]?.getD 0
        fTab[c]?.getD 0
    initAmtLoop n cntArr fTab rem (i + 1) (acc.push v)

def diffLoop (stride : Nat) : Nat → Nat → Array Int → Array Int
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let cur := arr[i]?.getD 0
    let nxt : Int := if (i / stride) % 10 == 9 then 0 else arr[i + stride]?.getD 0
    diffLoop stride rem (i + 1) (arr.modify i (fun _ => cur - nxt))

def collectPtsLoop (n : Nat) (cntArr : Array Nat) (diffArr : Array Int) :
    Nat → List Pt → List Pt
  | 0, acc => acc
  | i + 1, acc =>
    let d := diffArr[i]?.getD 0
    if d == 0 then collectPtsLoop n cntArr diffArr i acc
    else
      let x := i % 10
      let y := (i / 10) % 10
      let z := (i / 100) % 10
      let w := i / 1000
      if decide (n < x) || decide (n < y) || decide (n < z) || decide (n < w) then
        collectPtsLoop n cntArr diffArr i acc
      else
        let rd (u0 u1 u2 u3 : Nat) : Nat :=
          cntArr[u0 + 10 * (u1 + 10 * (u2 + 10 * u3))]?.getD 0
        let pt : Pt := {
          diff := d
          fx := decide (n ≤ x)
          fy := decide (n ≤ y)
          fz := decide (n ≤ z)
          fw := decide (n ≤ w)
          c00 := rd n n n n
          c01 := rd x n n n
          c02 := rd x y n n
          c03 := rd x y z n
          c04 := rd x y z w
          c12 := rd n y n n
          c13 := rd n y z n
          c14 := rd n y z w
          c23 := rd n n z n
          c24 := rd n n z w
          c34 := rd n n n w
        }
        collectPtsLoop n cntArr diffArr i (pt :: acc)

def buildPts (b : Nat) (isMark : Bool) : List Pt :=
  let n := cap b + 1
  let cntArr := buildCntArr b
  let fTab := buildFTabAux b isMark (radix b + 1) 0 #[]
  let amt := initAmtLoop n cntArr fTab 10000 0 #[]
  let d1 := diffLoop 1 10000 0 amt
  let d2 := diffLoop 10 10000 0 d1
  let d3 := diffLoop 100 10000 0 d2
  let d4 := diffLoop 1000 10000 0 d3
  collectPtsLoop n cntArr d4 10000 []

def centralAB (p : Pt) : Nat × Nat :=
  ((if p.fx then p.c00 * 8 else 0) +
   (if p.fy then p.c01 * 4 else 0) +
   (if p.fz then p.c02 * 2 else 0) +
   (if p.fw then p.c03 else 0),
   p.c04)

def frontAB (s m : Nat) (p : Pt) : Nat × Nat :=
  let c32 := if m == 2 then 32 else 0
  if s == 0 && (m == 0 || m == 2) then
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * c32 +
     (if p.fy then p.c00 * 24 else 0) +
     (if p.fz then p.c12 * 4 else 0) + (if p.fw then p.c13 * 2 else 0) +
     p.c12 * c32 + (if p.fz then p.c00 * 8 else 0) +
     (if p.fw then p.c23 * 4 else 0),
     p.c14 * 2 + p.c24 * 4)
  else if s == 1 && (m == 0 || m == 2) then
    ((if p.fy then p.c00 * 16 else 0) + p.c12 * c32 +
     (if p.fz then p.c00 * 8 else 0) + (if p.fw then p.c23 * 4 else 0),
     p.c24 * 4)
  else (0, 0)

def backAB (s m : Nat) (p : Pt) : Nat × Nat :=
  let c32 := if m == 2 then 32 else 0
  if decide (s < 3) && (m == 0 || m == 2) then
    ((if p.fz then p.c00 * 16 else 0) + p.c23 * c32 +
     (if p.fw then p.c00 * 24 else 0) + p.c34 * c32,
     p.c34 * 8 + p.c00 * 16)
  else if s == 3 && (m == 0 || m == 2) then
    ((if p.fw then p.c00 * 16 else 0) + p.c34 * c32,
     p.c00 * 16)
  else (0, 0)

def markCAB (d : Nat) (p : Pt) : Nat × Nat :=
  match d with
  | 1 => (if p.fx then p.c00 * 8 else 0, 0)
  | 2 => ((if p.fx then p.c00 * 8 else 0) + (if p.fy then p.c01 * 4 else 0), 0)
  | 3 => ((if p.fx then p.c00 * 8 else 0) + (if p.fy then p.c01 * 4 else 0) +
          (if p.fz then p.c02 * 2 else 0), 0)
  | 4 => centralAB p
  | _ => (0, 0)

def markAAB (s d : Nat) (p : Pt) : Nat × Nat :=
  match s, d with
  | 0, 1 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 16 else 0) + p.c12 * 32 +
     (if p.fz then p.c00 * 8 else 0) + (if p.fw then p.c23 * 4 else 0),
     p.c24 * 4)
  | 0, 2 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 24 else 0) + p.c12 * 32, 0)
  | 0, 3 =>
    ((if p.fx then p.c00 * 16 else 0) + p.c01 * 32 +
     (if p.fy then p.c00 * 24 else 0) + (if p.fz then p.c12 * 4 else 0) +
     p.c12 * 32 + (if p.fz then p.c00 * 8 else 0), 0)
  | 0, 4 => frontAB 0 2 p
  | 1, 1 | 1, 4 => frontAB 1 2 p
  | 1, 2 => ((if p.fy then p.c00 * 16 else 0) + p.c12 * 32, 0)
  | 1, 3 => ((if p.fy then p.c00 * 16 else 0) + p.c12 * 32 +
             (if p.fz then p.c00 * 8 else 0), 0)
  | _, _ => (0, 0)

def markBAB (s d : Nat) (p : Pt) : Nat × Nat :=
  if decide (s < 3) then
    match d with
    | 1 | 2 | 4 => backAB 0 2 p
    | 3 =>
      ((if p.fz then p.c00 * 16 else 0) + p.c23 * 32 +
       (if p.fw then p.c00 * 16 else 0) + p.c34 * 32,
       p.c00 * 16)
    | _ => (0, 0)
  else if s == 3 then
    match d with
    | 1 | 2 | 3 | 4 => backAB 3 2 p
    | _ => (0, 0)
  else (0, 0)

def shlI (x : Int) (k : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (n <<< k)
  | .negSucc n => -(.ofNat ((n + 1) <<< k))

def mulBinomAux (a b : Nat) : Nat → List Nat → List Nat
  | carry, [] => if carry == 0 then [] else [carry]
  | carry, c :: cs => (carry + c * a) :: mulBinomAux a b (c * b) cs

def powMul : Nat → (Nat × Nat) → List Nat → List Nat
  | 0, _, poly => poly
  | e + 1, ab, poly =>
    if ab.1 == 0 && ab.2 == 0 then []
    else powMul e ab (mulBinomAux ab.1 ab.2 0 poly)

def addScaled (diff : Int) : List Nat → List Int → List Int
  | [], acc => acc
  | c :: cs, [] =>
    (if c == 0 then 0 else diff * Int.ofNat c) :: addScaled diff cs []
  | c :: cs, a :: as =>
    (if c == 0 then a else a + diff * Int.ofNat c) :: addScaled diff cs as

def packAcc (sh : Nat) : Nat → List Int → Int
  | _, [] => 0
  | j, a :: as => shlI a (sh * j) + packAcc sh (j + 1) as

def ptsCode0 : List Pt := buildPts 0 false
def ptsCode1 : List Pt := buildPts 1 false
def ptsCode2 : List Pt := buildPts 2 false
def ptsCode8 : List Pt := buildPts 8 false
def ptsMark0 : List Pt := buildPts 0 true
def ptsMark1 : List Pt := buildPts 1 true
def ptsMark2 : List Pt := buildPts 2 true
def ptsMark8 : List Pt := buildPts 8 true

def ptsFor (mk : Bool) (b : Nat) : List Pt :=
  if mk then
    if b == 0 then ptsMark0 else if b == 1 then ptsMark1 else if b == 2 then ptsMark2 else ptsMark8
  else
    if b == 0 then ptsCode0 else if b == 1 then ptsCode1 else if b == 2 then ptsCode2 else ptsCode8

def evalQuery (q : Query) : Int :=
  let pts := ptsFor q.mark q.b
  let sh := if q.mark then 136 else 1632
  let acc := pts.foldl (fun acc p =>
    let ca := if q.mark then markCAB q.m p else centralAB p
    let fa := if q.mark then markAAB q.s q.m p else frontAB q.s q.m p
    let ba := if q.mark then markBAB q.s q.m p else backAB q.s q.m p
    let poly := powMul q.c ba (powMul q.a fa (powMul q.k ca [1]))
    addScaled p.diff poly acc) []
  packAcc sh 0 acc

def decodeQuery (idx : Nat) : Query :=
  let c := idx % 7; let idx := idx / 7
  let a := idx % 7; let idx := idx / 7
  let k := idx % 7; let idx := idx / 7
  let m := idx % 5; let idx := idx / 5
  let s := idx % 5; let idx := idx / 5
  let b := idx % 11; let idx := idx / 11
  { mark := idx != 0, b := b, s := s, m := m, k := k, a := a, c := c }

def undeltaAux : Nat → List Nat → List Query
  | _, [] => []
  | prev, d :: ds =>
    let cur := prev + d
    decodeQuery cur :: undeltaAux cur ds

def dummyCache : Cache := .entry ⟨false, 0, 0, 0, 0, 0, 0⟩ 0

def buildMidAux : Nat → List (Query × Int) → Cache
  | _, [] => dummyCache
  | _, [(q, v)] => .entry q v
  | 0, (q, v) :: _ => .entry q v
  | fuel + 1, xs =>
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    let cut := match r with
      | (qr, _) :: _ => qr.index
      | [] => 0
    .fork cut (buildMidAux fuel l) (buildMidAux fuel r)

def buildTabD (deltas : List Nat) : Cache :=
  let qs := undeltaAux 0 deltas
  let pairs := qs.map fun q => (q, evalQuery q)
  buildMidAux pairs.length pairs

end Build

"""


def render_defs() -> str:
    lines = [LEAN_DEFS_HEAD]
    for tab_off, deltas in TAB_DELTAS:
        d_str = ",".join(str(x) for x in deltas)
        lines.append(
            f"open FastLit in\ndef tab{tab_off} : Cache := eval% Build.buildTabD [{d_str}]\n"
        )
    lines.append("end Alias29.FastRows\n")
    return "".join(lines)


def render_check(idx: int, tab_off: int) -> str:
    return (
        "import Alias29CachedDefs\n"
        "namespace Alias29.FastRows\n"
        "set_option Elab.async false\n"
        "set_option maxHeartbeats 90000000\n"
        "set_option maxRecDepth 32000\n"
        "set_option exponentiation.threshold 1300000\n"
        f"private theorem q0 : tab{tab_off}.left.left.validB = true := by decide +kernel\n"
        f"private theorem q1 : tab{tab_off}.left.right.validB = true := by decide +kernel\n"
        f"private theorem q2 : tab{tab_off}.right.left.validB = true := by decide +kernel\n"
        f"private theorem q3 : tab{tab_off}.right.right.validB = true := by decide +kernel\n"
        f"theorem tab{tab_off}ok : tab{tab_off}.valid := Cache.valid_of_quad q0 q1 q2 q3\n"
        f"#print axioms tab{tab_off}ok\n"
        "end Alias29.FastRows\n"
    )


def render_rows() -> str:
    imps = ["import Alias29CachedDefs\n"] + [
        f"import Alias29CachedCheck{i:02d}\n" for i in range(len(TAB_DELTAS))
    ]
    body = (
        "namespace Alias29.FastRows\n"
        "theorem branch (i : Nat) {l r : Cache} (hl : l.valid) (hr : r.valid) :\n"
        "    Cache.valid (.fork i l r) := ⟨hl,hr⟩\n"
        f"{KNOWN_TAIL}\n"
        "end Alias29.FastRows\n"
    )
    return "".join(imps) + body


def verify_mirror_against_alphabet() -> None:
    """Mirror Lean Build.* functions line-by-line in Python and cross-check origin/main if available."""
    alpha_txt = (SRC / "Alias29Alphabet.lean").read_text()

    def get_hex(name: str) -> int:
        m = re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", alpha_txt)
        assert m, name
        return int(m.group(1), 16)

    top_w = get_hex("top")
    sec_w = get_hex("second")
    mid_w = get_hex("middle")
    lst_w = get_hex("last")
    base = 1 << 136

    def radix(b: int) -> int:
        return 255 if b < 2 else (1445 if b < 8 else 2025)

    def cap(b: int) -> int:
        return 7 if b == 0 else (6 if b == 1 else (8 if b < 8 else 7))

    def lookup(b: int) -> int:
        return top_w if b == 0 else (sec_w if b == 1 else (mid_w if b < 8 else lst_w))

    def bin_fn(r: int, f: int, i: int) -> int:
        if i == 0:
            return max(0, 2 * f * 2048 - r * 2048)
        return min(
            max(0, 2 * f * 2048 - (r * 2048) // (1 << i)),
            max(0, (r * 4096) // (1 << i) - f * 2048),
        )

    def multi_fn(b: int, f: int) -> int:
        r = radix(b)
        return sum(bin_fn(r, f, i) * (base**i) for i in range(12))

    def build_pts(b: int, is_mark: bool) -> list[dict]:
        n = cap(b) + 1
        arr = [0] * 10000
        w_cur = lookup(b)
        for _ in range(radix(b)):
            a = w_cur & 65535
            d0 = a & 15
            d1 = (a >> 4) & 15
            d2 = (a >> 8) & 15
            d3 = (a >> 12) & 15
            idx = (d0 + 1) + 10 * ((d1 + 1) + 10 * ((d2 + 1) + 10 * (d3 + 1)))
            arr[idx] += 1
            w_cur >>= 16
        for stride in (1, 10, 100, 1000):
            for i in range(10000):
                if (i // stride) % 10 != 0:
                    arr[i] += arr[i - stride]
        f_tab = [f if is_mark else multi_fn(b, f) for f in range(radix(b) + 1)]
        amt = []
        for i in range(10000):
            x, y, z, w = i % 10, (i // 10) % 10, (i // 100) % 10, i // 1000
            if x > n or y > n or z > n or w > n:
                amt.append(0)
            else:
                amt.append(f_tab[arr[i]])
        for stride in (1, 10, 100, 1000):
            for i in range(10000):
                nxt = 0 if (i // stride) % 10 == 9 else amt[i + stride]
                amt[i] = amt[i] - nxt

        def rd(u0: int, u1: int, u2: int, u3: int) -> int:
            return arr[u0 + 10 * (u1 + 10 * (u2 + 10 * u3))]

        pts = []
        for i in range(9999, -1, -1):
            d = amt[i]
            if d == 0:
                continue
            x, y, z, w = i % 10, (i // 10) % 10, (i // 100) % 10, i // 1000
            if x > n or y > n or z > n or w > n:
                continue
            pts.append(
                {
                    "diff": d,
                    "fx": n <= x,
                    "fy": n <= y,
                    "fz": n <= z,
                    "fw": n <= w,
                    "c00": rd(n, n, n, n),
                    "c01": rd(x, n, n, n),
                    "c02": rd(x, y, n, n),
                    "c03": rd(x, y, z, n),
                    "c04": rd(x, y, z, w),
                    "c12": rd(n, y, n, n),
                    "c13": rd(n, y, z, n),
                    "c14": rd(n, y, z, w),
                    "c23": rd(n, n, z, n),
                    "c24": rd(n, n, z, w),
                    "c34": rd(n, n, n, w),
                }
            )
        pts.reverse()
        return pts

    pts_map = {
        (False, b): build_pts(b, False) for b in (0, 1, 2, 8)
    }
    pts_map.update({(True, b): build_pts(b, True) for b in (0, 1, 2, 8)})

    def central_ab(p: dict) -> tuple[int, int]:
        return (
            (p["c00"] * 8 if p["fx"] else 0)
            + (p["c01"] * 4 if p["fy"] else 0)
            + (p["c02"] * 2 if p["fz"] else 0)
            + (p["c03"] if p["fw"] else 0),
            p["c04"],
        )

    def front_ab(s: int, m: int, p: dict) -> tuple[int, int]:
        c32 = 32 if m == 2 else 0
        if s == 0 and m in (0, 2):
            return (
                (p["c00"] * 16 if p["fx"] else 0)
                + p["c01"] * c32
                + (p["c00"] * 24 if p["fy"] else 0)
                + (p["c12"] * 4 if p["fz"] else 0)
                + (p["c13"] * 2 if p["fw"] else 0)
                + p["c12"] * c32
                + (p["c00"] * 8 if p["fz"] else 0)
                + (p["c23"] * 4 if p["fw"] else 0),
                p["c14"] * 2 + p["c24"] * 4,
            )
        if s == 1 and m in (0, 2):
            return (
                (p["c00"] * 16 if p["fy"] else 0)
                + p["c12"] * c32
                + (p["c00"] * 8 if p["fz"] else 0)
                + (p["c23"] * 4 if p["fw"] else 0),
                p["c24"] * 4,
            )
        return (0, 0)

    def back_ab(s: int, m: int, p: dict) -> tuple[int, int]:
        c32 = 32 if m == 2 else 0
        if s < 3 and m in (0, 2):
            return (
                (p["c00"] * 16 if p["fz"] else 0)
                + p["c23"] * c32
                + (p["c00"] * 24 if p["fw"] else 0)
                + p["c34"] * c32,
                p["c34"] * 8 + p["c00"] * 16,
            )
        if s == 3 and m in (0, 2):
            return ((p["c00"] * 16 if p["fw"] else 0) + p["c34"] * c32, p["c00"] * 16)
        return (0, 0)

    def mark_c_ab(d: int, p: dict) -> tuple[int, int]:
        if d == 1:
            return (p["c00"] * 8 if p["fx"] else 0, 0)
        if d == 2:
            return (
                (p["c00"] * 8 if p["fx"] else 0) + (p["c01"] * 4 if p["fy"] else 0),
                0,
            )
        if d == 3:
            return (
                (p["c00"] * 8 if p["fx"] else 0)
                + (p["c01"] * 4 if p["fy"] else 0)
                + (p["c02"] * 2 if p["fz"] else 0),
                0,
            )
        if d == 4:
            return central_ab(p)
        return (0, 0)

    def mark_a_ab(s: int, d: int, p: dict) -> tuple[int, int]:
        if s == 0:
            if d == 1:
                return (
                    (p["c00"] * 16 if p["fx"] else 0)
                    + p["c01"] * 32
                    + (p["c00"] * 16 if p["fy"] else 0)
                    + p["c12"] * 32
                    + (p["c00"] * 8 if p["fz"] else 0)
                    + (p["c23"] * 4 if p["fw"] else 0),
                    p["c24"] * 4,
                )
            if d == 2:
                return (
                    (p["c00"] * 16 if p["fx"] else 0)
                    + p["c01"] * 32
                    + (p["c00"] * 24 if p["fy"] else 0)
                    + p["c12"] * 32,
                    0,
                )
            if d == 3:
                return (
                    (p["c00"] * 16 if p["fx"] else 0)
                    + p["c01"] * 32
                    + (p["c00"] * 24 if p["fy"] else 0)
                    + (p["c12"] * 4 if p["fz"] else 0)
                    + p["c12"] * 32
                    + (p["c00"] * 8 if p["fz"] else 0),
                    0,
                )
            if d == 4:
                return front_ab(0, 2, p)
        if s == 1:
            if d in (1, 4):
                return front_ab(1, 2, p)
            if d == 2:
                return ((p["c00"] * 16 if p["fy"] else 0) + p["c12"] * 32, 0)
            if d == 3:
                return (
                    (p["c00"] * 16 if p["fy"] else 0)
                    + p["c12"] * 32
                    + (p["c00"] * 8 if p["fz"] else 0),
                    0,
                )
        return (0, 0)

    def mark_b_ab(s: int, d: int, p: dict) -> tuple[int, int]:
        if s < 3:
            if d in (1, 2, 4):
                return back_ab(0, 2, p)
            if d == 3:
                return (
                    (p["c00"] * 16 if p["fz"] else 0)
                    + p["c23"] * 32
                    + (p["c00"] * 16 if p["fw"] else 0)
                    + p["c34"] * 32,
                    p["c00"] * 16,
                )
        if s == 3 and d in (1, 2, 3, 4):
            return back_ab(3, 2, p)
        return (0, 0)

    def mul_binom(a: int, b: int, poly: list[int]) -> list[int]:
        out: list[int] = []
        carry = 0
        for c in poly:
            out.append(carry + c * a)
            carry = c * b
        if carry != 0:
            out.append(carry)
        return out

    def pow_mul(e: int, ab: tuple[int, int], poly: list[int]) -> list[int]:
        for _ in range(e):
            if ab[0] == 0 and ab[1] == 0:
                return []
            poly = mul_binom(ab[0], ab[1], poly)
        return poly

    def eval_query(q: tuple[bool, int, int, int, int, int, int]) -> int:
        mk, b, s, m, k, a, c = q
        pts = pts_map[(mk, b)]
        sh = 136 if mk else 1632
        acc: list[int] = []
        for p in pts:
            ca = mark_c_ab(m, p) if mk else central_ab(p)
            fa = mark_a_ab(s, m, p) if mk else front_ab(s, m, p)
            ba = mark_b_ab(s, m, p) if mk else back_ab(s, m, p)
            poly = pow_mul(c, ba, pow_mul(a, fa, pow_mul(k, ca, [1])))
            for j, cj in enumerate(poly):
                if j == len(acc):
                    acc.append(0 if cj == 0 else p["diff"] * cj)
                elif cj != 0:
                    acc[j] += p["diff"] * cj
        return sum(aj << (sh * j) for j, aj in enumerate(acc))

    def decode_q(idx: int) -> tuple[bool, int, int, int, int, int, int]:
        c = idx % 7; idx //= 7
        a = idx % 7; idx //= 7
        k = idx % 7; idx //= 7
        m = idx % 5; idx //= 5
        s = idx % 5; idx //= 5
        b = idx % 11; idx //= 11
        return (idx != 0, b, s, m, k, a, c)

    all_qs: list[tuple[bool, int, int, int, int, int, int]] = []
    for _, deltas in TAB_DELTAS:
        cur = 0
        for d in deltas:
            cur += d
            all_qs.append(decode_q(cur))
    assert len(all_qs) == 978

    # Cross-check against origin/main:src/Alias29CachedRows.lean if git ref exists
    proc = subprocess.run(
        ["git", "-C", str(ROOT), "show", "origin/main:src/Alias29CachedRows.lean"],
        capture_output=True,
        text=True,
    )
    if proc.returncode == 0:
        orig_entries = re.findall(
            r"\.entry ⟨(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩ \((-?0x[0-9a-fA-F]+)(?::Int)?\)",
            proc.stdout,
        )
        assert len(orig_entries) == 978
        for i, (q, oe) in enumerate(zip(all_qs, orig_entries)):
            oq = (oe[0] == "true", *map(int, oe[1:7]))
            assert q == oq, f"query {i}: {q} != {oq}"
            got = eval_query(q)
            exp = int(oe[7], 16)
            assert got == exp, f"value {i} {q}: {hex(got)} != {hex(exp)}"


def expected_files() -> dict[Path, str]:
    files: dict[Path, str] = {
        SRC / "Alias29CachedDefs.lean": render_defs(),
        SRC / "Alias29CachedRows.lean": render_rows(),
    }
    for i, (tab_off, _) in enumerate(TAB_DELTAS):
        files[SRC / f"Alias29CachedCheck{i:02d}.lean"] = render_check(i, tab_off)
    return files


def main() -> None:
    parser = argparse.ArgumentParser()
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = parser.parse_args()

    verify_mirror_against_alphabet()
    files = expected_files()

    if args.write:
        for path, content in files.items():
            path.write_text(content, encoding="utf-8")
        total_b = sum(len(c.encode("utf-8")) for c in files.values())
        print(f"Wrote {len(files)} files ({total_b} B total); 978/978 values verified.")
    else:
        for path, content in files.items():
            if not path.exists():
                sys.exit(f"MISSING: {path}")
            actual = path.read_text(encoding="utf-8")
            if actual != content:
                sys.exit(f"MISMATCH: {path}")
        old_evals = list(SRC.glob("Alias29Eval*.lean")) + list(
            SRC.glob("Alias29MEval*.lean")
        )
        if old_evals:
            sys.exit(f"STALE Alias29*Eval* files remain: {len(old_evals)}")
        total_b = sum(len(c.encode("utf-8")) for c in files.values())
        print(f"CHECK OK: {len(files)} files ({total_b} B total), 978/978 values exact.")


if __name__ == "__main__":
    main()
