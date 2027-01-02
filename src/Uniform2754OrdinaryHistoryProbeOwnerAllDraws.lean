import Uniform2754OrdinaryHistoryProbeOwnerContract
import Uniform2754OrdinaryHistoryProbeOwnerExpansion
import Uniform2754OrdinaryHistoryProbeOwnerJoint
import Uniform2754OrdinaryHistoryProbeOwnerSplitSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Assignment
open Signed
variable {D : Type} [DecidableEq D] {d : D} {S V : Finset D}

abbrev Prices := List (ℚ × ℚ)

def paid (g : D → ℚ × ℚ) (V : Finset D) : List D → ℚ
  | [] => 1
  | d::L => if d ∈ V then (g d).2 * paid g V L else paid g V L

def keep (g : D → ℚ × ℚ) (V : Finset D) : List D → Prices
  | [] => []
  | d::L => if d ∈ V then keep g V L else g d :: keep g V L

theorem peel (g : D → ℚ × ℚ) (V : Finset D) (L : List D) (R : Prices)
    (f : ℕ → ℚ) (n : ℕ) (b : ℚ) :
    mix (L.map (booked g V)) (fun i => b*mix R f i) n =
    b * paid g V L * mix (keep g V L ++ R) f n := by
  induction L generalizing n with
  | nil => simp [mix,paid,keep]
  | cons d L ih =>
    by_cases e : d ∈ V
    · rw [List.map_cons,mix,paid,keep,if_pos e,if_pos e,ih,booked,if_pos e]
      dsimp;ring
    rw [List.map_cons,mix,paid,keep,if_neg e,if_neg e,ih,ih,booked,if_neg e,
      List.cons_append,mix]
    ring

#print axioms peel
end Seam.Assignment
end

section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Signed

abbrev Cost := ℚ × ℚ
def Covers (x : Cost) (a : ℚ × Cost) :=
  0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 ≤ a.1 ∧
    x.1 ≤ a.1*a.2.1 ∧ x.2 ≤ a.1*a.2.2

theorem commute {L R : List Cost} (h : L.Perm R) (f : ℕ → ℚ) (i : ℕ) :
    mix L f i = mix R f i := by
  induction h generalizing i with
  | nil => rfl
  | cons x _ ih => rw [mix,mix,ih,ih]
  | swap x y l => simp only [mix];ring
  | trans _ _ ih jh => exact (ih i).trans (jh i)

theorem compare {L : List Cost} {K : List (ℚ × Cost)} (h : List.Forall₂ Covers L K)
    {f : ℕ → ℚ} (lo : ∀ i,0 ≤ f i) (i : ℕ) :
    0 ≤ mix L f i ∧ mix L f i ≤ (K.map Prod.fst).prod * mix (K.map Prod.snd) f i := by
  induction h generalizing i with
  | nil => simp [mix,lo]
  | @cons a b L K h _ ih =>
    obtain ⟨l,u,_,p,q⟩ := h
    have x := ih i
    have y := ih (i+1)
    rw [mix,List.map_cons,List.map_cons,List.prod_cons,mix]
    constructor
    · exact add_nonneg (mul_nonneg l x.1) (mul_nonneg u y.1)
    refine (add_le_add (mul_le_mul p x.2 x.1 (l.trans p))
      (mul_le_mul q y.2 y.1 (u.trans q))).trans_eq ?_
    ring

theorem cap {L R : List Cost} {K : List (ℚ × Cost)} (h : List.Forall₂ Covers L K)
    (order : (K.map Prod.snd).Perm R) {f : ℕ → ℚ} (lo : ∀ i,0 ≤ f i) (i : ℕ) :
    mix L f i ≤ (K.map Prod.fst).prod * mix R f i := by
  rw [←commute order]
  exact (compare h lo i).2

#print axioms cap
end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D E F A W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

def whole (a : Fin (n+1) → BidRow I p w q) :=
  receipt (a 0) (List.ofFn fun i : Fin n => a i.succ)

theorem grouped (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Owners D E F A W → Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78)
    (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : ℕ → Prices)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) E F A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (whole (a x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x ∈ Assignment.rows (univ : Finset D) E F A W r, direct v C (a x)) ≤
    (∏ i,(C i).M) * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card E) (Fintype.card F) (Fintype.card W)
        r cs (fun i k => mix (R k) (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) i)) 0 := by
  let f := positiveParts 0 (RimArithmetic.transfer (Fintype.card N))
  have zero : ∀ i,0 ≤ f i := fun i => le_max_left _ _
  have cm : 0 ≤ ∏ i,(C i).M :=
    prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C i).cap)
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  refine (expanded v tot low left right C (a x) size).trans (mul_le_mul_of_nonneg_left ?_ cm)
  rw [Assignment.peel,←factor]
  exact PhysicalSum.cap ok order zero 0
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D G A W : Type} [Fintype D] [Fintype G] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq G] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem allDraws (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Full D G A W → Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78)
    (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset G → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (whole (a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x, direct v C (a x)) ≤
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
    (∏ i,(C i).M) * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card G - B.card) B.card (Fintype.card W)
        r cs (fun i k => mix (R B r k) (positiveParts 0 (RimArithmetic.transfer (Fintype.card N))) i)) 0 := by
  rw [Assignment.decompose]
  apply sum_le_sum
  intro B _
  apply sum_le_sum
  intro r hr
  have h0 := PhysicalSum.grouped v tot low left right C (fun x => a (Assignment.pack B x))
    size g L h all r part (R B r) (proof B r hr)
  simpa only [Fintype.card_coe,card_compl] using h0
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
