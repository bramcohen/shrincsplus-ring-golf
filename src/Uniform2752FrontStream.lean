import Uniform2752FrontBuckets
import Uniform2752InteriorBandSieveProfileA

namespace Uniform2752FrontBuckets
open Uniform2752InteriorBandSieveGroup Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveProfileA
set_option autoImplicit false
set_option maxHeartbeats 1000000

def candidates : List (List Nat) :=
  ((chainsA arcsL MAXM 0 0 false 0).filter fun p =>
    decide (gapA arcsL 0 p ≤ MAXG)).filter fun p =>
      !(p.length == 3 && gapA arcsL 0 p == 0)

def emit (p : List Nat) : List (BinKey × Profile) :=
  (deleteA arcsL p).map fun r =>
    ((r.1, r.2.1, r.2.2, colOfA arcsL p, feeOfA arcsL p), profileA arcsL p)

def stream (col : Nat) :=
  (candidates.filter fun p => colOfA arcsL p == col).flatMap emit

theorem source_eq : entries = candidates.flatMap emit := by
  have selected : (shortSets.filter fun p => !(p.length == 3 && gapOf p == 0)) =
      candidates := by
    unfold candidates
    simp only [shortSets_eq, gapOf, gap_eq, arcs_eq]
  unfold entries
  rw [selected]
  apply congrArg (fun f : List Nat → List (BinKey × Profile) => candidates.flatMap f)
  funext p
  unfold emit
  simp only [delete_eq, colOf_eq, feeOf_eq, profile_eq, arcs_eq]

theorem emit_filter (p : List Nat) (col : Nat) :
    (emit p).filter (fun e => e.1.2.2.2.1 == col) =
      if colOfA arcsL p == col then emit p else [] := by
  unfold emit
  induction deleteA arcsL p with
  | nil => simp
  | cons a l ih =>
    cases h : (colOfA arcsL p == col) <;>
      simp only [List.map_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
      rw [ih]

theorem stream_eq (col : Nat) : stream col = entriesAt col := by
  rw [stream, entriesAt, source_eq]
  induction candidates with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.filter_append, emit_filter, List.filter_cons]
    cases h : (colOfA arcsL a == col) <;> simp only [Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, ih, List.nil_append]

def rawG (q r : Nat) (caps : List Nat) (i h : Nat) (k : BinKey) (P : List Profile) :=
  if k.2.1.length == i then
    (if i ≤ h then k.2.2.2.2 * k.2.2.1 *
      (mxOf q r i (P.map fun x =>
        (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))).getD (h-i) 0 else 0)
  else 0

theorem rawG_eq (q r : Nat) (caps : List Nat) (i h : Nat) :
    G q r caps i h = rawG q r caps i h := by
  funext k P
  unfold G rawG
  rw [mxOf_congr q r i (dedup (P.map fun x =>
    (x.1, x.2.1, mandatory caps x.2.2.2 x.2.2.1))) _ (fun x => mem_dedup x _) (h-i)]

theorem extra_stream (p : Nat → BinKey → Bool) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      splitSum p (rawG q r caps i h) n (stream col) := by
  rw [extra_buckets p n, rawG_eq, stream_eq]

#print axioms source_eq
#print axioms emit_filter
#print axioms stream_eq
#print axioms rawG_eq
#print axioms extra_stream

end Uniform2752FrontBuckets
