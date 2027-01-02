import Uniform2754OrdinaryHistoryProbePickBound
import Uniform2754OrdinaryHistoryProbeOwnerFlat
import Uniform2754OrdinaryHistoryProbeOwnerAllDraws
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D E F A W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem pooledFlat (v : Vector11 → ℚ)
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
        r cs (fun i k => mix (R k) (rateTable (Fintype.card N)) i)) 0 := by
  let f := rateTable (Fintype.card N)
  have zero : ∀ i,0 ≤ f i := rateLow _
  have cm : 0 ≤ ∏ i,(C i).M :=
    prod_nonneg fun i _ => (Nat.cast_nonneg _).trans (sparseCount (C i).cap)
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  refine (flat v tot low left right C (a x) size).trans (mul_le_mul_of_nonneg_left ?_ cm)
  rw [Assignment.peel,←factor]
  exact PhysicalSum.cap ok order zero 0

#print axioms pooledFlat
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D G A W : Type} [Fintype D] [Fintype G] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq G] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem fullFlat (v : Vector11 → ℚ)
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
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card N)) i)) 0 := by
  rw [Assignment.decompose]
  apply sum_le_sum
  intro B _
  apply sum_le_sum
  intro r hr
  have h0 := PhysicalSum.pooledFlat v tot low left right C (fun x => a (Assignment.pack B x))
    size g L h all r part (R B r) (proof B r hr)
  simpa only [Fintype.card_coe,card_compl] using h0

#print axioms fullFlat
end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
section
section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
open Wide.History2754
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]
  [Fintype N] [DecidableEq N]

theorem packetBound (start : H → Choice) (b : H → Run) (early late : Chart) (f : Job D H)
    (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Full (D ⊕ early.D) late.D (↥(Assignment.common start b)) (↥(Assignment.extra start b)) → Fin (n+1) → BidRow I p w q)
    (realize : ∀ y,packet start b early late f y ≤ direct v C (a y))
    (size : Fintype.card N + (n+1) ≤ 78)
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start b)) → ℚ} {z : (↥(Assignment.common start b)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start b)) (↥(Assignment.extra start b)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (whole (a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x : Named D early.D late.D start b,packet start b early late f x) ≤
    ∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    (∏ i,(C i).M) * mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start b)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card N)) i)) 0 := by
  exact (sum_le_sum (fun y _ => realize y)).trans
    (fullFlat v tot low left right C a size g L h all part R proof)
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


abbrev Rest (X : Type) := (X × PhysicalRanks.Column) × Vector11
def atoms (a : Fin n → BidRow I p w q) := Fintype.piFinset (fun k => (a k).choices)
def fields (a : Fin n → BidRow I p w q) (i : Fin n → I) :=
  Fintype.piFinset (fun k => ((a k).pool (i k) ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
    (univ : Finset Vector11))

def zipAtoms (i : Fin n → I) (y : Fin n → Rest X) : Fin n → Atom I X := fun k => ⟨i k,y k⟩

theorem splitAtoms (a : Fin n → BidRow I p w q) (g : (Fin n → Atom I X) → ℚ) :
    (∑ y ∈ Fintype.piFinset (fun k => domain (a k)),g y) =
    ∑ i ∈ atoms a,∑ y ∈ fields a i,g (zipAtoms i y) := by
  symm
  trans ∑ t ∈ (atoms a).sigma (fields a),g (zipAtoms t.1 t.2)
  · rw [sum_sigma]
  refine sum_bij (fun t _ => zipAtoms t.1 t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨hi,hy⟩ := mem_sigma.mp ht
    exact Fintype.mem_piFinset.mpr (fun k => mem_sigma.mpr
      ⟨Fintype.mem_piFinset.mp hi k,Fintype.mem_piFinset.mp hy k⟩)
  · rintro ⟨i,y⟩ _ ⟨j,z⟩ _ e
    have u : i=j := funext fun k => congrArg Sigma.fst (congrFun e k)
    have s : y=z := funext fun k =>
      congrArg (fun t : Atom I X => t.2) (congrFun e k)
    rw [u,s]
  intro y hy
  refine ⟨⟨fun k => (y k).1,fun k => (y k).2⟩,?_,rfl⟩
  exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr
    (fun k => (mem_sigma.mp (Fintype.mem_piFinset.mp hy k)).1),
    Fintype.mem_piFinset.mpr (fun k => (mem_sigma.mp (Fintype.mem_piFinset.mp hy k)).2)⟩
end

variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


def fixed (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) (i : Fin n → I) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,∑ y ∈ fields a i,
        (∏ k, PhysicalSum.fee v (a k) (zipAtoms i y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (zipAtoms i y k)) then (1:ℚ) else 0)


theorem byChoice (v : Vector11 → ℚ) (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) :
    direct v C a = ∑ i ∈ atoms a, fixed v C a i := by
  unfold direct fixed
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,sum_comm (s := atoms a)]
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  exact splitAtoms a (fun y =>
        (∏ k, PhysicalSum.fee v (a k) (y k)) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x (fun k => read (y k)) then (1:ℚ) else 0))

theorem fixedLow (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow I p w q) {i : Fin n → I}
    (hi : i ∈ atoms a) : 0 ≤ fixed v C a i := by
  unfold fixed
  refine sum_nonneg fun z _ => mul_nonneg ?_ (sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (prod_nonneg fun k _ => ?_) (by split <;> simp))
  · exact mul_nonneg (by unfold Pool.scale; positivity) (prod_nonneg fun j _ =>
      div_nonneg (low _) (by positivity))
  exact div_nonneg (mul_nonneg ((a k).low _ (Fintype.mem_piFinset.mp hi k)) (low _)) (by positivity)
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
