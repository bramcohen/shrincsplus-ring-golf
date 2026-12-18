import Uniform2754ChainRimLate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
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

def dormant (g : H → Status) (r : H → Choice) (b : H → Run)
    (j : darkLabels g r b) := unspentFee (endUnits (status g r b j.val))

theorem inactiveQuote (j : darkLabels g r b) (hj : j ∈ remainders) :
    quoted 256 (f0 j.val) (1,dormant g r b j) := by
  have away := mem_compl.mp hj
  have off : ∀ i,((y0).1 i).val ≠ j.val := fun i eq =>
    away (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext eq⟩))
  have ff := offBoth (y:=y0) (j:=j.val) off
  have l : j.val ∉ univ.image (back r b y0) := by
    intro hit
    obtain ⟨i,_,e⟩ := mem_image.mp hit
    exact away (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,Subtype.ext e⟩))
  refine vacant d root score A Z y0 u g j.val ff.1 ff.2 l _ 256 ?_ le_rfl ?_
  · cases status g r b j.val <;> simp only [endUnits] <;> (try split) <;> omega
  have dark : (status g r b j.val).live ≠ true := j.property
  simp only [basicWeight,if_true,Flex.assigned,if_neg dark,one_mul,density,le_refl]

theorem earlyQuote (base : ↥(Assignment.common r b) → ℚ)
    (ready : ∀ n : ↥(Assignment.common r b),startsAt u (g n.val) d (base n))
    (pos : ∀ n,0 ≤ base n)
    (ok : (picks A Z).Nonempty) (lo : ∀ i,∀ t ∈ A.menu i,d.val ≤ t.d.val)
    (k : ℕ) (a : D ⊕ A.D) (ha : a ∉ earlyShared x) :
    quoted k (f0 (x.1 a).val) (base (x.1 a),padded k (cost a)) := by
  refine nonshared (earlyAll root score (y:=y0) ready ok lo a) ok ?_ (pos _) k
  intro hit
  obtain ⟨i,_,eq⟩ := mem_image.mp hit
  apply ha
  rw [earlyShared,mem_filter]
  have eq' : nextSide (Assignment.common r b) (eligibleLate b) ((y0).2 i) = (x.1 a).val := eq
  rw [readPack] at eq'
  split at eq'
  · rename_i hi
    have off := (mem_sdiff.mp (x.2.2 ⟨i,hi⟩).property).2
    change (x.2.2 ⟨i,hi⟩).val = (x.1 a).val at eq'
    exact (off (eq'.symm ▸ (x.1 a).property)).elim
  rename_i hi
  exact ⟨mem_univ _,⟨i,mem_compl.mpr hi⟩,Subtype.ext eq'⟩

#print axioms earlyQuote
#print axioms inactiveQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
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

def firstOr (M : List Z.D) (i : Z.D) (R : ℕ) := if M.head? = some i then 12 else R

theorem placed (base : ↥(Assignment.common r b) → ℚ)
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
    (inactiveQuote d root score A Z h B x) (earlyQuote d root score A Z B x base ready pos ok lo _)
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

#print axioms placed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
