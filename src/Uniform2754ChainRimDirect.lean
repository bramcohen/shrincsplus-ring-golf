import Uniform2754ChainRimLedger
import Uniform2754ChainRimPanel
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

variable {H : Type} [Fintype H] [DecidableEq H] (d : Fin 4)
    {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)
    (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)

def Charges (v : ℚ) : Prop :=
  ∃ (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ),
    (∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      Panel (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (feesAt d root score early late u g r b order) B r0 (P B r0)) ∧
    (∑ i ∈ range 4, postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i) ≤ v

theorem chargesBound [Fact _root_.Uniform2754.WarmReplay] (size : Fintype.card H ≤ 28) {v : ℚ}
    (paid : Charges d root score early late u g r b v) :
    best d root score early late u g r b ≤ v := by
  obtain ⟨order,P,limit,p⟩ := paid
  exact (terminalBest d root score early late u g r b size order P limit).trans p

def Menus (m : Mask) (s : Selection) (f : Mask → ℚ) (n : ℕ) :=
  ∃ A B : Board H,
    (∀ x t a z,EligibleCharts (b:=b) d m x a z →
      Charges (D:=t.D) d (fun _ => none)
        (fun v => t.apply v (fun _ => 0)) a z u g r b (A x t a z) ∧
      Charges (D:=Unit ⊕ t.D) d (fun v => some ((Assignment.separate v).1 ()))
        (fun v => t.apply (Assignment.separate v).2 (fun _ => 0)) a z u g r b (B x t a z)) ∧
    ∀ x,atRow n d m r b s A B x ≤ max 0 (f (maskOf 8 (Choice.plain ∘ b) x))

theorem tariffs [Fact _root_.Uniform2754.WarmReplay] (size : Fintype.card H ≤ 28) {m : Mask} {s : Selection} {f : Mask → ℚ} {n : ℕ}
    (p : Menus d u g r b m s f n) : Tariffs u n d m g r b s f := by
  obtain ⟨A,B,checks,pay⟩ := p
  refine ⟨A,B,?_,pay⟩
  intro x t a z cert
  exact ⟨chargesBound _ _ _ _ _ _ _ _ _ size (checks x t a z cert).1,
    chargesBound _ _ _ _ _ _ _ _ _ size (checks x t a z cert).2⟩

def Audit (choose : Guide) (Y : Band → Tables) :=
  ∀ j : Band, j.val < 3 → ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d : Fin 4,
  let u := Event.width i
  ∀ (a : ℕ) (g : Fin n → Status),Well 7 g → ∀ m ∈ Bands.first d,∀ r ∈ Wide.available u 7 g,
    0 < Bands.transition g u 7 m r → Bands.activations g r < 26 →
    ∀ z ∈ Wide.available u 8 (Bands.Cohorts.moved 7 g r),Bands.activations (Bands.Cohorts.moved 7 g r) z < 26 →
      0 < (∏ x,Wide.fee u 8 (Bands.Cohorts.moved 7 g r x) (z x)) →
      Bands.tag false ∅ (max (max a (Bands.activations g r)) (Bands.activations (Bands.Cohorts.moved 7 g r) z)) = j →
      Menus d u g (Choice.plain ∘ r) z m (choose i n d m g (Choice.plain ∘ r) z)
        (fun v => Bands.Cohorts.profile z (Bands.Cohorts.moved 7 g r) (Bands.Cohorts.lookup g r m (Y j i n d) v)) n

theorem direct [Fact _root_.Uniform2754.WarmReplay] {choose : Guide} {Y : Band → Tables} (h : Audit choose Y) :
    Bands.Cohorts.ChainRim.Direct choose Y := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  exact tariffs _ _ _ _ _ (by simpa using hi)
    (h j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk)

#print axioms direct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
