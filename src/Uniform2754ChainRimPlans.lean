import Uniform2754ChainRimSeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}
variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

theorem allPanels {c : ℕ} {P : Finset G → ℕ → ℚ} {a : Full D G N W → J → Bool → ℚ}
    (hq : q ≤ 28) (plans : ∀ B : Finset G, ∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      LocalPlan q c a B r (P B r)) :
    ∃ σ : Full D G N W → Seq J,
    ∀ B : Finset G, ∀ r ∈ range (Fintype.card D+1),
      feasible (Fintype.card D) (Fintype.card G) B.card (Fintype.card N) (Fintype.card W) r →
      Panel q c (fun x i => a x (label (σ x) i)) B r (P B r) := by
  have pp := fun B r hr h => seatPanel hq (plans B r hr h)
  choose! σ hs using pp
  obtain ⟨order,ho⟩ := patch (D:=D) (G:=G) (N:=N) (W:=W)
    (fun B x => σ B (whereShared x).card (Assignment.pack B x))
  refine ⟨order,?_⟩
  intro B r hr ok
  obtain ⟨g,L,m,z,cs,Y,X,nd,hL,part,s,final⟩ := hs B r hr ok
  refine ⟨g,L,m,z,cs,Y,X,nd,hL,part,?_,final⟩
  intro x hx
  have key : (whereShared x).card = r := (mem_filter.mp hx).2.2
  simp only [ho,key]
  exact s x hx

section
open Pool.BatchData Reentry.Partial.Flex.Wide.History2754.Witness

variable {H : Type} [Fintype H] [DecidableEq H] (d : Fin 4)
    {D' : Type} [Fintype D'] [DecidableEq D'] (root : (D' ↪ H) → Option H)
    (score : (D' ↪ H) → H → ℕ) (early late : Chart)
    (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)


theorem fromSeats (hq : Fintype.card H ≤ 28) (P : Finset late.D → ℕ → ℚ) {v : ℚ}
    (plans : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D' ⊕ early.D)+1),
      feasible (Fintype.card (D' ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      LocalPlan (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (fun (y : namedRows D' early late r b) (j : darkLabels g r b) =>
          unitFee d root score early late y u g j.val) B r0 (P B r0))
    (sum : (∑ i ∈ range 4, postedPart (Fintype.card (D' ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i) ≤ v) :
    Charges d root score early late u g r b v := by
  obtain ⟨ord,checks⟩ := allPanels (D:=D' ⊕ early.D) (G:=late.D)
    (N:=↥(Assignment.common r b)) (W:=↥(Assignment.extra r b)) (J:=darkLabels g r b)
    (c:=Fintype.card {j : H // BatchData.active g r b j}) (P:=P)
    (a:=fun y j => unitFee d root score early late y u g j.val) hq (by
      simpa only [Fintype.card_coe] using plans)
  refine ⟨ord,P,?_,sum⟩
  intro B r0 hr h
  exact checks B r0 hr (by simpa only [Fintype.card_coe] using h)
end
#print axioms fromSeats
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
