import Uniform2754ChainRimWarmPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ}


variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "y0" => (Assignment.pack B x)
local notation "f0" => (unitFee d root score A Z y0 u g)
local notation "cost" => (earlyMenu d root score A Z y0)


local notation "remainders" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) (later h y0))


local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)


/-- This is the sole point where the updated no-ticket pairRate enters the new price. -/
def IdleBound (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (d : Fin 4)
    (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart) (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B),
    (picks A Z).Nonempty → ∀ j ∈ rest (Function.Embedding.trans (Prod.fst x) (pool h))
       (later h (Assignment.pack B x)),
    quoted 256 (unitFee d root score A Z (Assignment.pack B x) u g j.val)
      (1,dormant g r b j)
theorem placed (idle : IdleBound u g r b) (base : ↥(Assignment.common r b) → ℚ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n)
    (ok : (picks A Z).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (w : ℕ) (high : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset = univ) (nd' : M.Nodup) (full' : M.toFinset = univ) :
    let a := fun i => padded (earlyK q0 n1 n2) (cost i)
    let z := fun i => padded (firstOr Z M i (lateK q0 n1 n2)) (endMenu A Z y0 w i)
    Seat q0 n1 n2 (earlyShared x).card (fun j : darkLabels g r b => f0 j.val)
      (Assignment.keep a (earlyShared x) L ++ (M.map z ++ (remainders).toList.map (dormant g r b)))
      ((∏ n ∈ Assignment.support x,base n)*Assignment.paid a (earlyShared x) L) := by
  intro a z
  refine assign (later h y0) L M nd full nd' full' (Assignment.support x)
    (earlyShared x) x.1 (pool h) (sharedLabels h B x) (fun d => mem_union_left _ (mem_image_of_mem _ (mem_univ d)))
    (unusedSupport h B x) a z base (dormant g r b) (fun j => f0 j.val) _ (.refl _)
    (idle D d root score A Z h B x ok) (earlyQuote d root score A Z B x base ready pos ok lo _)
    ?_ ?_
  · intro i hi
    have off : M.head? ≠ some i := by
      cases M with
      | nil => simp
      | cons j M =>
        intro eq
        have e : j = i := Option.some.inj eq
        exact (List.nodup_cons.mp nd').1 (e.symm ▸ hi)
    simp only [z,firstOr,if_neg off]
    exact lateQuote d root score A Z h B x base ready pos ok lo w high _ (earlyK q0 n1 n2) i
  intro i hi
  have eq : M.head? = some i := hi
  simp only [z,firstOr,if_pos eq]
  exact lateQuote d root score A Z h B x base ready pos ok lo w high _ (earlyK q0 n1 n2) i


end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ}


variable [DecidableEq D] (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A Z : Chart)
    (h : Clear g r b) (B : Finset Z.D)
    (x : Side (D ⊕ A.D) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "y0" => (Assignment.pack B x)
local notation "f0" => (unitFee d root score A Z y0 u g)
local notation "cost" => (earlyMenu d root score A Z y0)


local notation "remainders" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) (later h y0))


local notation "q0" => Fintype.card H
local notation "n1" => Fintype.card (D ⊕ Chart.D A)
local notation "n2" => Fintype.card (Chart.D Z)


open Signed
def unpaidList (g : H → Status) (r : H → Choice) (b : H → Run) (t m : ℕ) := sleepers (Fintype.card (darkLabels g r b) - ((Assignment.common r b).card + (Assignment.extra r b).card)) (Fintype.card (darkLabels g r b) - (n1+n2-t))
      ((∑ j,high g r b j) - m - B.card)

theorem localQuote (idle : IdleBound u g r b) (base : ↥(Assignment.common r b) → ℚ)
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
          unitFee d root score A Z y u g j.val) B t target := by
  refine ⟨rates,L,base,zFlag h,cs,M.map (lastClass (H:=H) (D:=D) A Z B w M),
    unpaidList (D:=D) A Z B g r b t,nd,full,part,?_,?_⟩
  · intro x0 hx
    have c : (earlyShared x0).card = t :=
      (earlyCount x0).trans (mem_filter.mp hx).2.2
    have pa := placed d root score A Z h B x0 idle base ready pos ok lo w freshCap0 L M nd full nd' full'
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


end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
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
theorem checked [Fact _root_.Uniform2754.WarmReplay] (idle : IdleBound u g r b) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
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
    refine localQuote d root score A Z h B idle base ready pos ok lo w fresh0 L M l l' m m'
      (fun i => padded (earlyK (Fintype.card H) (Fintype.card (D ⊕ A.D)) (Fintype.card Z.D)) (fees i))
      ?_ cs part t _ check
    intro x
    rw [consistent]
  rename_i bad
  rw [noMenu h bad]
  exact check

