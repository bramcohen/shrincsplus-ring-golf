import Uniform2754OrdinaryHistoryProbePickGuide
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

theorem pooledNet (c : ℕ) (a : Owners D E F A W → Prices)
    (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : ℕ → Prices)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) E F A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers ((a x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x ∈ Assignment.rows (univ : Finset D) E F A W r, mix (a x) (rateTable c) 0) ≤
    mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card E) (Fintype.card F) (Fintype.card W)
        r cs (fun i k => mix (R k) (rateTable c) i)) 0 := by
  let f := rateTable c
  have zero : ∀ i,0 ≤ f i := rateLow _
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  rw [Assignment.peel,←factor]
  exact PhysicalSum.cap ok order zero 0

#print axioms pooledNet
end Seam.PhysicalSum

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Assignment Signed Reentry.Uniform2754.HighSource.Rolling
variable {D G A W : Type} [Fintype D] [Fintype G] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq G] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem fullNet (c : ℕ) (a : Full D G A W → Prices)
    (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset G → ℕ → ℕ → Prices)
    (proof : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers ((a (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x, mix (a x) (rateTable c) 0) ≤
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
    mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card G - B.card) B.card (Fintype.card W)
        r cs (fun i k => mix (R B r k) (rateTable c) i)) 0 := by
  rw [Assignment.decompose]
  apply sum_le_sum
  intro B _
  apply sum_le_sum
  intro r hr
  have h0 := PhysicalSum.pooledNet c (fun x => a (Assignment.pack B x))
    g L h all r part (R B r) (proof B r hr)
  simpa only [Fintype.card_coe,card_compl] using h0

#print axioms fullNet
end Seam.PhysicalSum

end

section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

open Signed

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)

def numericList (u : ℕ) (g : H → Status) (y : Named D early.D late.D r b)
    (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  (netList true (fun i => unitFee d root score early late y u g (label i)))

theorem groupedNumeric (u : ℕ) (g0 : H → Status) (start : H → Choice) (run : H → Run) (value : ℚ)
    (order : Named D early.D late.D start run → bookings g0 start run)
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start run)) → ℚ} {z : (↥(Assignment.common start run)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start run)) (↥(Assignment.extra start run)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (numericList d root score early late u g0 (Assignment.pack B x) (order (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L))
    (valueOK : (∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start run)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card {j : H // active g0 start run j})) i)) 0) ≤ value) :
    numericBound d root score early late u g0 start run value := by
  refine ⟨order,?_⟩
  exact (PhysicalSum.fullNet (Fintype.card {j : H // active g0 start run j})
    (fun x => numericList d root score early late u g0 x (order x))
    g L h all part R proof).trans valueOK

#print axioms groupedNumeric
end BatchData
end Seam.Pool
end

namespace Seam.Assignment
open Signed

def coeff : List (ℚ × ℚ) → ℕ → ℚ
  | [],i => if i=0 then 1 else 0
  | a::L,i => a.1 * coeff L i + if i=0 then 0 else a.2 * coeff L (i-1)

theorem vanished (L : List (ℚ × ℚ)) (i : ℕ) (large : L.length < i) : coeff L i = 0 := by
  induction L generalizing i with
  | nil => simp [coeff,show i ≠ 0 by simpa using large.ne']
  | cons a L ih =>
    rw [List.length_cons] at large
    rw [coeff,if_neg (by omega : i≠0),ih _ (by omega),ih _ (by omega)]
    ring

def dot (n : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) (j : ℕ) :=
  ∑ i ∈ range (n+1),p i * f (j+i)

theorem mixDot (L : List (ℚ × ℚ)) (f : ℕ → ℚ) (j : ℕ) :
    mix L f j = dot L.length (coeff L) f j := by
  induction L generalizing j with
  | nil => simp [mix,dot,coeff]
  | cons a L ih =>
    rw [mix,ih,ih,List.length_cons]
    unfold dot
    simp only [coeff,add_mul,sum_add_distrib]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [vanished L (L.length+1) (by omega),mul_zero,zero_mul,add_zero,mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    conv_rhs => rw [sum_range_succ']
    rw [if_pos rfl,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,mul_assoc]
    rw [show j+1+i=j+(i+1) by omega]

#print axioms mixDot
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
