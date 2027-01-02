import Uniform2754OrdinaryHistoryProbePickBound
import Uniform2754OrdinaryHistoryProbeOwnerFlat
import Uniform2754OrdinaryHistoryProbeOwnerSplitSum
import Uniform2754OrdinaryHistoryProbeOwnerContract
import Uniform2754OrdinaryHistoryProbeOwnerExpansion
import Uniform2754OrdinaryHistoryProbeOwnerJoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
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

end Seam.PhysicalSum
end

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

end Seam.Assignment
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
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

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable {n : ℕ} {A B : Chart} (u : A.D ↪ H) (t : B.D ↪ H) (labels : Fin n → H)
abbrev PairBid := Option Wide.Ticket × Option Wide.Ticket
abbrev Pick (A B : Chart) := (A.D → Wide.Ticket) × (B.D → Wide.Ticket)
def picks (A B : Chart) := Fintype.piFinset A.menu ×ˢ Fintype.piFinset B.menu
def projected (p : Pick A B) (k : Fin n) : PairBid :=
  (writeAt u p.1 (labels k),writeAt t p.2 (labels k))

theorem projectInj (early : ∀ i,∃ k,labels k=u i) (late : ∀ i,∃ k,labels k=t i) :
    Function.Injective (projected (A:=A) (B:=B) u t labels) := by
  intro p r h
  apply Prod.ext
  · funext i
    obtain ⟨k,e⟩ := early i
    have eq := congrArg Prod.fst (congrFun h k)
    simpa only [projected,e,own,Option.some.injEq] using eq
  funext i
  obtain ⟨k,e⟩ := late i
  have eq := congrArg Prod.snd (congrFun h k)
  simpa only [projected,e,own,Option.some.injEq] using eq

end Seam.Assignment
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}

theorem packetDirect (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow PairBid p w q) (labels : Fin n → H)
    (f : Job D H) (y : Named D A.D B.D start b)
    (early : ∀ i,∃ k,labels k=(Assignment.front start b y).2 i)
    (late : ∀ i,∃ k,labels k=back start b y i)
    (member : ∀ e ∈ picks A B,∀ k,
      projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e k ∈ (a k).choices)
    (bound : ∀ e ∈ picks A B,
      f (Assignment.front start b y).1 (writeAt (Assignment.front start b y).2 e.1) (writeAt (back start b y) e.2) ≤
      fixed v C a (projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e)) :
    packet start b A B f y ≤ direct v C a := by
  let Y := projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels
  rw [byChoice]
  trans ∑ i ∈ (picks A B).image Y, fixed v C a i
  · rw [sum_image (projectInj (A:=A) (B:=B) _ _ _ early late).injOn]
    have h := sum_le_sum bound
    rw [picks,sum_product] at h
    exact h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => fixedLow v low C a hi)
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact Fintype.mem_piFinset.mpr (member e he)

end Seam.PhysicalSum
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
  (r : H → Choice) (b : H → Run) (y : Named D E G r b)

def firstOwners := univ.image (front r b y).1
def unspent := openOwners (Witness.block (firstOwners r b y) r) b

theorem unspentEarly (i : E) : (front r b y).2 i ∈ unspent r b y := by
  unfold unspent
  rw [blockFirst]
  refine mem_sdiff.mpr ⟨(y.1 (.inr i)).property,?_⟩
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have h' : y.1 (.inl j)=y.1 (.inr i) := Subtype.ext e
  cases y.1.injective h'

theorem acceptsLate (i : G) : back r b y i ∈ eligibleLate b :=
  (sideRange (commonSub r b) _).mpr ⟨y.2 i,rfl⟩

def clip (d : PairBid) : Wide.Bids H :=
  (fun j => if j ∈ unspent r b y then d.1 else none,
   fun j => if j ∈ eligibleLate b then d.2 else none)

theorem clipEarly (d : PairBid) (j : H) (t : Wide.Ticket)
    (e : (clip r b y d).1 j=some t) :
    Witness.block (firstOwners r b y) r j=.plain .dark ∧ b j=.dark := by
  by_cases h : j ∈ unspent r b y
  · exact (mem_filter.mp h).2
  simp [clip,h] at e

theorem clipLate (d : PairBid) (j : H) (t : Wide.Ticket)
    (e : (clip r b y d).2 j=some t) : b j=.dark := by
  by_cases h : j ∈ eligibleLate b
  · exact (mem_filter.mp h).2
  simp [clip,h] at e

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
  (r : H → Choice) (b : H → Run) (y : Named D E G r b)

def both (e : E → Wide.Ticket) (g : G → Wide.Ticket) : Wide.Bids H :=
  (writeAt (front r b y).2 e,writeAt (back r b y) g)

def atOwner (o : Wide.Bids H) (j : H) : PairBid := (o.1 j,o.2 j)

theorem localClip (e : E → Wide.Ticket) (g : G → Wide.Ticket) (j : H) :
    atOwner (clip r b y (atOwner (both r b y e g) j)) j = atOwner (both r b y e g) j := by
  apply Prod.ext
  · by_cases h : j ∈ unspent r b y
    · simp [atOwner,clip,h]
    have a : j ∉ univ.image (front r b y).2 := by
      intro z
      obtain ⟨i,_,rfl⟩ := mem_image.mp z
      exact h (unspentEarly r b y i)
    simp [atOwner,clip,h,both,remote _ _ _ a]
  by_cases h : j ∈ eligibleLate b
  · simp [atOwner,clip,h]
  have a : j ∉ univ.image (back r b y) := by
    intro z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact h (acceptsLate r b y i)
  simp [atOwner,clip,h,both,remote _ _ _ a]

theorem clipBox {X : Type} (p : X → Path) (L : H → Finset X) (w : Path)
    (e : E → Wide.Ticket) (g : G → Wide.Ticket) (j : H) :
    Wide.pairBox p L w (clip r b y (atOwner (both r b y e g) j)) j =
      Wide.pairBox p L w (both r b y e g) j := by
  have h := localClip r b y e g j
  obtain ⟨a,c⟩ := Prod.mk.inj h
  unfold Wide.pairBox
  rw [a,c]

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
