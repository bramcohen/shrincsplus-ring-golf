import Uniform2754OrdinaryHistoryProbePickAdjDot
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
namespace Seam.Assignment
open Signed

abbrev Vectors := List (ℚ × ℚ)

theorem mixCat (A B : Vectors) (f : ℕ → ℚ) (i : ℕ) :
    mix (A ++ B) f i = mix A (mix B f) i := by
  induction A generalizing i with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append,mix,ih]

def entry (d e s R r : ℕ) (cs : List Block) (Y : Vectors) (X : ℕ → Vectors)
    (f : ℕ → ℚ) (h : ℕ) :=
  let D := d + (e-r)
  ((h.choose r * e.descFactorial r * D.factorial * R.descFactorial s : ℕ) : ℚ) *
    aggregate cs (fun a k => if a=D then dot Y.length (coeff Y)
      (mix (X k) f) (h-r) else 0)

theorem adjEntry (A Y : Vectors) (X : ℕ → Vectors) (e s R r : ℕ) (cs : List Block)
    (f : ℕ → ℚ) :
    mix A (bill A.length e s R r cs (fun i k => mix (Y ++ X k) f i)) 0 =
    ∑ h ∈ range (A.length+1),coeff A h * entry A.length e s R r cs Y X f h := by
  rw [mixDot,dot]
  apply sum_congr rfl
  intro h _
  simp only [Nat.zero_add,entry,bill,mixCat,mixDot Y]

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def feasible (d e s n m r : ℕ) :=
  d ≤ n ∧ e ≤ n+m ∧ s ≤ m ∧ s ≤ e ∧ r ≤ d ∧ r ≤ e-s ∧ d+(e-s-r) ≤ n

theorem feasibleSide (B : Finset G) (r : ℕ) (y : Side D N W B)
    (hy : y ∈ rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r) :
    feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r := by
  have dh := Fintype.card_le_of_embedding y.1
  have eh := Fintype.card_le_of_embedding (pack B y).2
  rw [Fintype.card_sum] at eh
  have sh := Fintype.card_le_of_embedding y.2.2
  rw [Fintype.card_coe] at sh
  have parts := card_le_univ (support y)
  have small := card_le_univ (whereShared y)
  have earlier := card_le_univ (earlyShared y)
  rw [supportCard,Fintype.card_coe,card_compl,(mem_filter.mp hy).2.2] at parts
  rw [Fintype.card_coe,card_compl,(mem_filter.mp hy).2.2] at small
  rw [earlyCount,(mem_filter.mp hy).2.2] at earlier
  exact ⟨dh,eh,sh,card_le_univ B,earlier,small,parts⟩

def channel (d e s : ℕ) :=
  if d>12 ∨ e>12 then if s>3 then 3 else 2 else if s>3 then 1 else 0

theorem capacity (d e s n m r : ℕ) (h : feasible d e s n m r) :
    d+e-r ≤ n+m ∧ (channel d e s < 2 → d+e-r ≤ 24) ∧
    (channel d e s = 0 → s ≤ 3) := by
  unfold feasible at h
  unfold channel
  by_cases p : d>12 ∨ e>12 <;> by_cases t : s>3 <;>
    simp only [if_pos,if_neg,p,t,↓reduceIte] <;> omega

end Seam.Assignment
end

namespace Seam.PhysicalSum
open Assignment Signed
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def pane (d e s R r : ℕ) (cs : List Assignment.Block) (A Y : Vectors)
    (X : ℕ → Vectors) (c : ℕ) :=
  ∑ h ∈ range (d+1),coeff A h * entry d (e-s) s R r cs Y X (rateTable c) h

theorem adjPane (c : ℕ) (a : Full D G N W → Vectors)
    (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : N → ℚ} {z : N → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (B : Finset G) (r : ℕ) (Y : Vectors) (X : ℕ → Vectors)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (a (Assignment.pack B x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ (Y ++ X (∑ j ∈ support x,z j))) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
      mix (a (Assignment.pack B x)) (rateTable c) 0) ≤
      pane (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c := by
  have e : (L.map g).length = Fintype.card D := by
    rw [List.length_map,←List.toFinset_card_of_nodup h,all,card_univ]
  have t := adjEntry (L.map g) Y X (Fintype.card G-B.card) B.card (Fintype.card W)
    r cs (rateTable c)
  rw [e] at t
  unfold pane
  rw [←t]
  have k := pooledNet c (fun x => a (Assignment.pack B x)) g L h all r part
    (fun k => Y ++ X k) proof
  simpa only [Fintype.card_coe,card_compl] using k

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Assignment Signed
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def postedPart (d e n m : ℕ) (P : Finset G → ℕ → ℚ) (i : ℕ) :=
  ∑ B : Finset G,∑ r ∈ range (d+1),
    if feasible d e B.card n m r ∧ channel d e B.card=i then P B r else 0

theorem fourParts (c : ℕ) (a : Full D G N W → Vectors) (P : Finset G → ℕ → ℚ)
    (limit : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      (∑ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
        mix (a (Assignment.pack B x)) (rateTable c) 0) ≤ P B r) :
    (∑ x,mix (a x) (rateTable c) 0) ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card D) (Fintype.card G) (Fintype.card N) (Fintype.card W) P i := by
  rw [Assignment.decompose]
  unfold postedPart
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro B _
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro r hr
  by_cases valid : feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r
  · have small : channel (Fintype.card D) (Fintype.card G) B.card ∈ range 4 := by
      rw [mem_range]
      unfold Assignment.channel
      split_ifs <;> decide
    simp only [valid,true_and,sum_ite_eq,if_pos small]
    exact limit B r hr valid
  have empty : Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r = ∅ :=
    eq_empty_of_forall_notMem fun x hx => valid (feasibleSide B r x hx)
  simp only [empty,sum_empty,valid,false_and,if_false,sum_const_zero,le_refl]

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Assignment Signed
def reserveAt (n : ℕ) (first : Bool) (i : ℕ) : ℕ :=
  if first ∧ i=0 then 12 else 32+6*(n-i)

def protectedCost (n : ℕ) (first : Bool) (i : ℕ) (fee : Bool → ℚ) : Cost :=
  (max (fee false) ((reserveAt n first i:ℚ)*fee true),fee true)

theorem indexedNet {n : ℕ} (first : Bool) (fee : Fin n → Bool → ℚ) :
    netList first fee =
      List.ofFn (fun i : Fin n => protectedCost n first i.val (fee i)) := by
  induction n generalizing first with
  | zero => simp [netList]
  | succ n ih =>
    rw [netList,List.ofFn_succ,ih]
    congr 1
    · simp only [protectedCost,reserveAt,Fin.val_zero,Nat.sub_zero,and_true]
      cases first <;> norm_num
    apply congrArg List.ofFn
    funext i
    simp [protectedCost,reserveAt]

theorem indexedCover {n : ℕ} (fee : Fin n → Bool → ℚ) (K : Fin n → ℚ × Cost)
    (ok : ∀ i,Covers (protectedCost n true i.val (fee i)) (K i)) :
    List.Forall₂ Covers (netList true fee) (List.ofFn K) := by
  rw [indexedNet]
  suffices ∀ (k : ℕ) (f : Fin k → Cost) (g : Fin k → ℚ × Cost),
      (∀ i,Covers (f i) (g i)) → List.Forall₂ Covers (List.ofFn f) (List.ofFn g)
    from this _ _ _ ok
  intro k
  induction k with
  | zero => intro f g _;simp
  | succ k ih =>
    intro f g covers
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (covers 0) (ih _ _ fun i => covers i.succ)

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Assignment Signed

/-- Place the exempt late owner first. The remaining rows run from
    the strongest unselected fees to early-only and finally late fees. -/
def schedule (q n d e r i : ℕ) : ℕ :=
  if i=0 then 12 else
    if d>12 ∨ e>12 then max 104 (32+6*(q-1))
    else if n-i ≤ e then 104 else if n-i < d+e-r then 170 else 256

theorem protectedBound {n q : ℕ} (small : n ≤ q) (size : q ≤ 28)
    (d e r : ℕ) (i : Fin n) :
    reserveAt n true i.val ≤ schedule q n d e r i.val := by
  unfold schedule reserveAt
  by_cases head : i.val=0
  · simp [head]
  simp only [head,and_false,if_false]
  split_ifs <;> omega

def quoted (k : ℕ) (f : Bool → ℚ) (w : ℚ × Cost) :=
  0 ≤ f false ∧ 0 ≤ f true ∧ 0 ≤ w.1 ∧
  f false ≤ w.1*w.2.1 ∧ (k:ℚ)*f true ≤ w.1*w.2.1 ∧ f true ≤ w.1*w.2.2

theorem scheduledCover {n q : ℕ} (small : n ≤ q) (size : q ≤ 28)
    (d e r : ℕ) (fee : Fin n → Bool → ℚ) (K : Fin n → ℚ × Cost)
    (ok : ∀ i,quoted (schedule q n d e r i.val) (fee i) (K i)) :
    List.Forall₂ Covers (netList true fee) (List.ofFn K) := by
  apply indexedCover
  intro i
  obtain ⟨lo,hi,w,left,pad,right⟩ := ok i
  have fewer : (reserveAt n true i.val:ℚ) ≤ (schedule q n d e r i.val:ℚ) :=
    by exact_mod_cast protectedBound small size d e r i
  exact ⟨lo.trans (le_max_left _ _),hi,w,max_le left
    ((mul_le_mul_of_nonneg_right fewer hi).trans pad),right⟩

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Assignment Signed
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]
    {q n : ℕ}

/-- Each feasible combination of fresh labels and repeated owners can use
a separate set of prices. Includes every degree through the population. -/
def PanelProof (q c : ℕ) (a : Full D G N W → Fin n → Bool → ℚ)
    (B : Finset G) (r : ℕ) (price : ℚ) : Prop :=
  ∃ (g : D → Cost) (L : List D) (m : N → ℚ) (z : N → ℕ)
    (cs : List Assignment.Block) (Y : Vectors) (X : ℕ → Vectors),
    L.Nodup ∧ L.toFinset=univ ∧ Partition m z univ cs ∧
    (∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
      ∃ K : Fin n → ℚ × Cost,
      (∀ i,quoted (schedule q n (Fintype.card D) (Fintype.card G) r i.val)
        (a (Assignment.pack B x) i) (K i)) ∧
      ((List.ofFn K).map Prod.snd).Perm
        (Assignment.keep g (earlyShared x) L ++ (Y ++ X (∑ j ∈ support x,z j))) ∧
      ((List.ofFn K).map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) ∧
      pane (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c ≤ price

theorem adjAll (small : n ≤ q) (size : q ≤ 28)
    (c : ℕ) (a : Full D G N W → Fin n → Bool → ℚ) (P : Finset G → ℕ → ℚ)
    (limit : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      PanelProof q c a B r (P B r)) :
    (∑ x,mix (netList true (a x)) (rateTable c) 0) ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card D) (Fintype.card G) (Fintype.card N) (Fintype.card W) P i := by
  apply fourParts c (fun x => netList true (a x))
  intro B r hr valid
  obtain ⟨g,L,m,z,cs,Y,X,h,all,part,proof,price⟩ := limit B r hr valid
  refine (adjPane c (fun x => netList true (a x)) g L h all part B r Y X ?_).trans price
  intro x hx
  obtain ⟨K,cov,perm,total⟩ := proof x hx
  exact ⟨List.ofFn K,scheduledCover small size _ _ _ _ K cov,perm,total⟩

end Seam.PhysicalSum
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H : Type} [Fintype H] [DecidableEq H]
open Assignment PhysicalSum
namespace BatchData
variable (d : Fin 4)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

open Signed

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)


variable (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)


abbrev namedRows (D : Type) (early late : Chart) (r : H → Choice) (b : H → Run) :=
  Named D early.D late.D r b

def feesAt (order : namedRows D early late r b → bookings g r b)
    (y : namedRows D early late r b) (i : Fin (Fintype.card (darkLabels g r b))) :=
  unitFee d root score early late y u g
    ((Fintype.equivFin (darkLabels g r b)).symm (order y i)).val

theorem adjTerminal (size : Fintype.card H ≤ 28)
    (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ)
    (limit : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      PanelProof (Fintype.card H) (Fintype.card {j : H // active g r b j})
        (feesAt d root score early late u g r b order) B r0 (P B r0)) :
    best d root score early late u g r b ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i := by
  apply (bestIff d root score early late u g r b _).mp
  refine ⟨order,?_⟩
  have small : Fintype.card (darkLabels g r b) ≤ Fintype.card H :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have t := adjAll small size (Fintype.card {j : H // active g r b j})
    (feesAt d root score early late u g r b order) P
    (fun B r0 hr h => limit B r0 hr (by simpa only [Fintype.card_coe] using h))
  simp only [Fintype.card_coe] at t
  exact t

end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
