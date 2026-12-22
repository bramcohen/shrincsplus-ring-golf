import Uniform2754ChainRimReach
import Uniform2754ChainRimNone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}


variable (h : Clear g r b) (base : ↥(Assignment.common r b) → ℚ)
    (cs : List Assignment.Block) (w : ℕ)

def Calculated (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ) (v : ℚ) :=
  let q := Fintype.card H
  let d := Fintype.card (D ⊕ A.D)
  let e := Fintype.card Z.D
  let c := Fintype.card {j : H // BatchData.active g r b j}
  let N := (Assignment.common r b).card
  let W := (Assignment.extra r b).card
  if (picks A Z).Nonempty then
    ∃ (P : Finset Z.D → ℕ → ℚ),
      (∀ B : Finset Z.D,∀ t ∈ range (d+1),feasible d e B.card N W t →
        ∃ (L : List (D ⊕ A.D)) (M : List Z.D),
        L.Nodup ∧ L.toFinset = univ ∧ M.Nodup ∧ M.toFinset = univ ∧
        cell d e B.card W t cs (L.map fun i => padded (earlyK q d e) (fees i))
          (M.map (lastClass (H:=H) (D:=D) A Z B w M))
          (unpaidList (D:=D) A Z B g r b t) c ≤ P B t) ∧
      (∑ i ∈ range 4,postedPart d e N W P i) ≤ v
  else 0 ≤ v

variable {u : ℕ} {d : Fin 4} {s : Selection}
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n) (part : Assignment.Partition base (zFlag h) univ cs)
    (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (size : Fintype.card H ≤ 28)

include ready pos part fresh0 size in
theorem checked [Fact _root_.Uniform2754.WarmReplay] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (fees : D ⊕ A.D → Bool → ℚ) (consistent : ∀ y : Named D A.D Z.D r b,
      earlyMenu d root score A Z y = fees)
    (v : ℚ) (check : Calculated (g:=g) (r:=r) (b:=b) cs w A Z fees v) :
    best d root score A Z u g r b ≤ v := by
  unfold Calculated at check
  dsimp only at check
  split at check
  · rename_i ok
    obtain ⟨P,proof,limit⟩ := check
    refine chargesBound _ _ _ _ _ _ _ _ _ size (fromSeats d root score A Z u g r b size P ?_ limit)
    intro B t ht valid
    obtain ⟨L,M,l,l',m,m',check⟩ := proof B t ht valid
    refine localQuote d root score A Z h B base ready pos ok lo w fresh0 L M l l' m m'
      (fun i => padded (earlyK (Fintype.card H) (Fintype.card (D ⊕ A.D)) (Fintype.card Z.D)) (fees i))
      ?_ cs part t _ check
    intro x
    rw [consistent]
  rename_i bad
  rw [noMenu h bad]
  exact check

include ready pos part fresh0 size in
theorem chartRecover [Fact _root_.Uniform2754.WarmReplay] {m : Mask} {n : ℕ} {f : Mask → ℚ} (P Q : Board H)
    (priced : ∀ x (t : Scored H) tag,Tags t tag → ∀ a z,EligibleCharts (b:=b) d m x a z →
      Calculated (g:=g) (r:=r) (b:=b) cs w a z (plainCosts (a:=t) d a tag) (P x t a z) ∧
      Calculated (g:=g) (r:=r) (b:=b) cs w a z (shiftCosts (a:=t) d a tag) (Q x t a z))
    (row : ∀ x,atRow n d m r b s P Q x ≤ max 0 (f (maskOf 8 (Choice.plain ∘ b) x))) :
    Tariffs u n d m g r b s f := by
  refine recover P Q ?_ row
  intro x t ht a z elig
  obtain ⟨tag,tagged⟩ := ht
  obtain ⟨pl,sh⟩ := priced x t tag tagged a z elig
  exact ⟨checked h base cs w ready pos part fresh0 size _ _ (lowerSlot elig) _
    (plainPrice d a z tagged) _ pl,checked h base cs w ready pos part fresh0 size _ _
    (lowerSlot elig) _ (shiftPrice d a z tagged) _ sh⟩

#print axioms checked
#print axioms chartRecover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
