import Uniform2754ChainRimDormant
import Uniform2754ChainRimPlans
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


open Signed
def zFlag (k : ↥(Assignment.common r b)) := high g r b (pool h k)
def unpaidList (g : H → Status) (r : H → Choice) (b : H → Run) (t m : ℕ) := sleepers (Fintype.card (darkLabels g r b) - (n1+n2-t))
      ((∑ j,high g r b j) - m - B.card)

theorem exchange {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}
    {f : J → Bool → ℚ} {P Q : Vectors} {s : ℚ} (h : Seat q d e r f P s) (perm : P.Perm Q) :
    Seat q d e r f Q s := by
  obtain ⟨K,p,v,a,z,h⟩ := h
  dsimp only at h
  obtain ⟨nd,all,hp,ha,hz,s,t,u,w,ord,eq⟩ := h
  exact ⟨K,p,v,a,z,nd,all,hp,ha,hz,s,t,u,w,ord.trans perm,eq⟩

def lastClass (w : ℕ) (M : List Z.D) (i : Z.D) :=
  padded (firstOr Z M i (lateK q0 n1 n2))
    (if i ∈ B then (fun flag => ChainRim.fresh (Z.menu i) w flag / 2048) else menu (Z.menu i) lateUnit)

theorem localQuote (base : ↥(Assignment.common r b) → ℚ)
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
    have pa := placed d root score A Z h B x0 base ready pos ok lo w freshCap0 L M nd full nd' full'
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
    have hg := grouped h B x0
    rw [c] at hg
    exact hg
  simpa only [Fintype.card_coe] using check

#print axioms localQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
