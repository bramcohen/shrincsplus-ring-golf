import Uniform2752LocalFourSeats
import Uniform2752LocalFourPlaced

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, fourth step: `checked1` is `checked` for the second fee. A calculated row of
panels (`Calculated`, which does not mention the fee) bounds `best1`. `noMenu1` says `best1 = 0`
when no pick exists, since then no label is idle and `fee1` is `unitFee`; `localQuote1` is the
local plan of a block of seats under `fee1`, built from `placed1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
open Signed
variable {g : H → Status} {u : ℕ}
variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)
local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)

theorem noMenu1 (h : Clear g r b) (off : ¬ (picks A Z).Nonempty) (u : ℕ) :
    best1 d root score A Z u g r b ≤ 0 := by
  have busy : ∀ y j, Pool.BatchData.fee1 d root score A Z u g r b y j =
      unitFee d root score A Z y u g j :=
    fun y j => funext fun flag => fee1_busy d root score A Z u g r b y j flag (fun hh => off hh.1)
  have eq : numericBound1 d root score A Z u g r b 0 := by
    obtain ⟨sort,limit⟩ := (bestIff d root score A Z u g r b 0).mpr
      (le_of_eq (noMenu h off u d root score))
    refine ⟨sort,le_trans (le_of_eq ?_) limit⟩
    refine sum_congr rfl fun y _ => ?_
    simp only [numericFee1,numericFee,busy]
  exact (best1Iff d root score A Z u g r b 0).mp eq

variable (base : ↥(Assignment.common r b) → ℚ)

theorem localQuote1 (idle1 : IdleBound1 u g r b) (base : ↥(Assignment.common r b) → ℚ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n)
    (ok : (picks A Z).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (w : ℕ) (freshCap0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset = univ) (nd' : M.Nodup) (full' : M.toFinset = univ)
    (rates : D ⊕ A.D → Cost)
    (consistent : ∀ x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B,
      (fun i => padded (earlyK q0 n1 n2) (earlyMenu d root score A Z (Assignment.pack B x) i)) = rates)
    (cs : List Assignment.Block) (part : Partition base (zFlag h) univ cs)
    (t : ℕ) (target : ℚ)
    (check : cell n1 n2 B.card (Assignment.extra r b).card t cs (L.map rates)
      (M.map (lastClass (H:=H) (D:=D) A Z B w M))
      (unpaidList (D:=D) A Z B g r b t)
      (Fintype.card {j : H // BatchData.active g r b j}) ≤ target) :
    LocalPlan q0 (Fintype.card {j : H // BatchData.active g r b j})
        (fun (y : namedRows D A Z r b) (j : darkLabels g r b) =>
          Pool.BatchData.fee1 d root score A Z u g r b y j.val) B t target := by
  refine ⟨rates,L,base,zFlag h,cs,M.map (lastClass (H:=H) (D:=D) A Z B w M),
    unpaidList (D:=D) A Z B g r b t,nd,full,part,?_,?_⟩
  · intro x0 hx
    have c : (earlyShared x0).card = t :=
      (earlyCount x0).trans (mem_filter.mp hx).2.2
    have pa := placed1 d root score A Z h B x0 idle1 base ready pos ok lo w freshCap0 L M nd full nd' full'
    dsimp only at pa
    have eq : (fun i => padded (firstOr Z M i (lateK q0 n1 n2))
        (endMenu A Z (Assignment.pack B x0) w i)) = lastClass (H:=H) (D:=D) A Z B w M := by
      funext i
      unfold lastClass
      congr 1
      funext flag
      simp only [endMenu,freshPack]
      split <;> rfl
    rw [consistent x0,eq,c] at pa
    apply exchange pa
    apply List.Perm.append_left
    apply List.Perm.append_left
    have hg := priced h B x0
    rw [c] at hg
    exact hg
  simpa only [Fintype.card_coe] using check

variable (cs : List Assignment.Block) (w : ℕ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n) (part : Assignment.Partition base (zFlag h) univ cs)
    (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (size : Fintype.card H ≤ 28)

include ready pos part fresh0 size in
theorem checked1 (idle1 : IdleBound1 u g r b)
    (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (fees : D ⊕ A.D → Bool → ℚ) (consistent : ∀ y : Named D A.D Z.D r b,
      earlyMenu d root score A Z y = fees)
    (v : ℚ) (check : Calculated (g:=g) (r:=r) (b:=b) cs w A Z fees v) :
    best1 d root score A Z u g r b ≤ v := by
  unfold Calculated at check
  dsimp only at check
  split at check
  · rename_i ok
    obtain ⟨P,proof,limit⟩ := check
    refine chargesBound1 _ _ _ _ _ _ _ _ _ size (fromSeats1 d root score A Z u g r b size P ?_ limit)
    intro B t ht valid
    obtain ⟨L,M,l,l',m,m',check⟩ := proof B t ht valid
    refine localQuote1 d root score A Z h B idle1 base ready pos ok lo w fresh0 L M l l' m m'
      (fun i => padded (earlyK (Fintype.card H) (Fintype.card (D ⊕ A.D)) (Fintype.card Z.D)) (fees i))
      ?_ cs part t _ check
    intro x
    rw [consistent]
  rename_i bad
  exact (noMenu1 d root score A Z h bad u).trans check

#print axioms noMenu1
#print axioms localQuote1
#print axioms checked1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
