import Top2752Recovery
import HT3HeapSuffix
import HT3HeapLookup
import HT3HeapFilter

/-! The list lemmas at the recovery model's newP, pairsB, useB lookup
and loneB predicates. No instruction semantics are needed. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false

def partner (t : Nat) (p : Nat × Nat) := if t % 2 = 0 then p.2 else p.1

theorem draw_order (j : Nat) (X Y : List Ent) (t : Nat) :
    (newP j X Y t).Pairwise (fun a b => partner t a < partner t b) := by
  unfold newP
  split
  · rename_i even
    split
    · exact .nil
    · exact range_order _ _ _ (partner t) (fun i => by simp [partner,even])
  · rename_i odd
    split
    · exact .nil
    · exact range_order _ _ _ (partner t) (fun i => by simp [partner,odd])

theorem draw_tail {j t c : Nat} {X Y : List Ent} {p : Nat × Nat} {ps : List (Nat × Nat)}
    (hit : suffix (partner t) c (newP j X Y t) = p :: ps) :
    c ≤ partner t p ∧ suffix (partner t) (partner t p + 1) (newP j X Y t) = ps :=
  suffix_tail (draw_order j X Y t) hit

theorem pair_rows (j : Nat) (le re : List Ent) (L R : List Nat) :
    (rows L R).filter (fun p => agree j (atE le p.1) (atE re p.2)) = pairsB j le re L R :=
  filter_rows _ L R

theorem frozen_pair (F extra : List Ent) (p : Nat × Nat) :
    ((F ++ extra).take F.length).findIdx? (fun e => e.li == p.1 && e.ri == p.2) =
    F.findIdx? (fun e => e.li == p.1 && e.ri == p.2) :=
  frozen_lookup F extra _

theorem compact_output (es : List Ent) (out : List Nat) (m : Nat → Nat)
    (start : Segment m 0 out) :
    let result := compact (lone Ent.v es) out.length 0 0 m
    result.1 = (loneB es out).length ∧ Segment result.2 0 (loneB es out) ∧
      result.1 ≤ out.length :=
  compact_lone Ent.v es out m start

end Alias29.U2752.Top.HeapReturn
