import Uniform2754OrdinaryHistoryProbePickBare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D E F A W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem pooledAny (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Owners D E F A W → Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78)
    (base : ℚ) (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : ℕ → Prices)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) E F A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x ∈ Assignment.rows (univ : Finset D) E F A W r, direct v C (a x)) ≤
    (∏ i,(C i).M) * base * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card E) (Fintype.card F) (Fintype.card W)
        r cs (fun i k => mix (R k) (rateTable (Fintype.card N)) i)) 0 := by
  let f := rateTable (Fintype.card N)
  have zero : ∀ i,0 ≤ f i := rateLow _
  have cm : 0 ≤ ∏ i,(C i).M :=
    prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C i).cap)
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  rw [mul_assoc (∏ i,(C i).M) base]
  refine (everyFlat v tot low left right C (a x) size).trans (mul_le_mul_of_nonneg_left ?_ cm)
  rw [Assignment.peel,←mul_assoc,←factor]
  exact PhysicalSum.cap ok order zero 0

#print axioms pooledAny
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D G A W : Type} [Fintype D] [Fintype G] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq G] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem fullAny (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Full D G A W → Fin n → BidRow I p w q)
    (size : Fintype.card N + n ≤ 78)
    (base : ℚ) (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset G → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (wholeList (a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = base*((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x, direct v C (a x)) ≤
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
    (∏ i,(C i).M) * base * mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card G - B.card) B.card (Fintype.card W)
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card N)) i)) 0 := by
  rw [Assignment.decompose]
  apply sum_le_sum
  intro B _
  apply sum_le_sum
  intro r hr
  have h0 := PhysicalSum.pooledAny v tot low left right C (fun x => a (Assignment.pack B x))
    size base g L h all r part (R B r) (proof B r hr)
  simpa only [Fintype.card_coe,card_compl] using h0

#print axioms fullAny
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
