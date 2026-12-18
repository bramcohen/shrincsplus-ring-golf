import Uniform2754OrdinaryHistoryProbePickAdjPad
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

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

#print axioms adjAll
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
