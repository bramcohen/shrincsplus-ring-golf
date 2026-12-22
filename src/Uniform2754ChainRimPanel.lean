import Uniform2754ChainRimAccepted
import Uniform2754OrdinaryHistoryProbePickAdjTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

/-- Change the terminal price before summing. The restriction c+n≤28
then only uses the original number of owners, independent of the grouping. -/
theorem nonneg (c i : ℕ) : 0 ≤ price c i := by
  unfold price
  split
  · unfold pulse0; split <;> norm_num
  positivity

section
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}


variable {D E F A W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype A] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq A] [DecidableEq W]
  [Fintype N] [DecidableEq N]

theorem foldNet (c : ℕ) (a : Owners D E F A W → Prices)
    (g : D → Cost) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) {m : A → ℚ} {z : A → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : ℕ → Prices)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) E F A W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers ((a x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) :
    (∑ x ∈ Assignment.rows (univ : Finset D) E F A W r, mix (a x) (ChainRim.price c) 0) ≤
    mix (L.map g)
      (Assignment.bill (Fintype.card D) (Fintype.card E) (Fintype.card F) (Fintype.card W)
        r cs (fun i k => mix (R k) (ChainRim.price c) i)) 0 := by
  let f := ChainRim.price c
  have zero : ∀ i,0 ≤ f i := nonneg _
  rw [←Assignment.contract (E:=E) (F:=F) (W:=W) g L h all r part]
  apply sum_le_sum
  intro x hx
  obtain ⟨K,ok,order,factor⟩ := proof x hx
  rw [Assignment.peel,←factor]
  exact PhysicalSum.cap ok order zero 0

end

section
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def cell (d e s R r : ℕ) (cs : List Assignment.Block) (A Y : Vectors)
    (X : ℕ → Vectors) (c : ℕ) :=
  ∑ h ∈ range (d+1),coeff A h * entry d (e-s) s R r cs Y X (ChainRim.price c) h

theorem foldPane (c : ℕ) (a : Full D G N W → Vectors)
    (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    {m : N → ℚ} {z : N → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (B : Finset G) (r : ℕ) (Y : Vectors) (X : ℕ → Vectors)
    (proof : ∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (a (Assignment.pack B x)) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ (Y ++ X (∑ j ∈ support x,z j))) ∧
      (K.map Prod.fst).prod = (∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L) :
    (∑ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
      mix (a (Assignment.pack B x)) (ChainRim.price c) 0) ≤
      cell (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c := by
  have e : (L.map g).length = Fintype.card D := by
    rw [List.length_map,←List.toFinset_card_of_nodup h,all,card_univ]
  have t := adjEntry (L.map g) Y X (Fintype.card G-B.card) B.card (Fintype.card W)
    r cs (ChainRim.price c)
  rw [e] at t
  unfold cell
  rw [←t]
  have k := foldNet c (fun x => a (Assignment.pack B x)) g L h all r part
    (fun k => Y ++ X k) proof
  simpa only [Fintype.card_coe,card_compl] using k

end

section
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]
    {q n : ℕ}

/-- Each feasible combination of fresh labels and repeated owners can use
a separate set of prices. Includes every degree through the population. -/
def Panel (q c : ℕ) (a : Full D G N W → Fin n → Bool → ℚ)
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
      cell (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c ≤ price

theorem terminal [Fact _root_.Uniform2754.WarmReplay] (small : n ≤ q) (size : q ≤ 28)
    (c : ℕ) (length : c+n ≤ 28) (a : Full D G N W → Fin n → Bool → ℚ) (P : Finset G → ℕ → ℚ)
    (limit : ∀ B : Finset G,∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      Panel q c a B r (P B r)) :
    (∑ x,mix (netList true (a x)) (rateTable c) 0) ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card D) (Fintype.card G) (Fintype.card N) (Fintype.card W) P i := by
  apply fourParts c (fun x => netList true (a x))
  intro B r hr valid
  simp only [fun fee => exactNet fee length]
  obtain ⟨g,L,m,z,cs,Y,X,h,all,part,proof,price⟩ := limit B r hr valid
  refine (foldPane c (fun x => netList true (a x)) g L h all part B r Y X ?_).trans price
  intro x hx
  obtain ⟨K,cov,perm,total⟩ := proof x hx
  exact ⟨List.ofFn K,scheduledCover small size _ _ _ _ K cov,perm,total⟩

end

open Pool.BatchData
variable {H : Type} [Fintype H] [DecidableEq H] (d : Fin 4)
    {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)
    (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)

theorem terminalBest [Fact _root_.Uniform2754.WarmReplay] (size : Fintype.card H ≤ 28)
    (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ)
    (limit : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      Panel (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (feesAt d root score early late u g r b order) B r0 (P B r0)) :
    best d root score early late u g r b ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i := by
  apply (bestIff d root score early late u g r b _).mp
  refine ⟨order,?_⟩
  have small : Fintype.card (darkLabels g r b) ≤ Fintype.card H :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have count : Fintype.card {j : H // BatchData.active g r b j} + Fintype.card (darkLabels g r b) ≤ 28 := by
    unfold darkLabels
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (BatchData.active g r b)
    omega
  have t := terminal small size (Fintype.card {j : H // BatchData.active g r b j}) count
    (feesAt d root score early late u g r b order) P
    (fun B r0 hr h => limit B r0 hr (by simpa only [Fintype.card_coe] using h))
  simp only [Fintype.card_coe] at t
  exact t

#print axioms terminalBest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
