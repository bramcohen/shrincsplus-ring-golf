import Uniform2754CarrierSlotRecord
import Uniform2754CarrierSlotPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
variable {n q s f r : ℕ} {A : Finset (Fin n)} {P : Menu}
  {ds : List (Fin 4)} {xs : List (Hybrid.Record (Fin n))}
set_option maxHeartbeats 2000000

def schedule (P : Menu) (r q f s : ℕ) : Schedule := fun d a =>
  _root_.Uniform2754.CarrierSlot.menu (ruleOf q s d (P d a)) r (quota s q f d a)

theorem schedule_nn (P : Menu) (r q f s : ℕ) : Positive (schedule P r q f s) := by
  intro d a
  exact menu_nn (u:=ruleOf q s d (P d a))
    (fun k => ⟨markerNN (stampVisit s d k) true,markerNN (stampVisit s d k) false⟩) r _

def rowOf (R : Finset (Fin n)) (s r : ℕ) :
    List (Fin 4) → List (Hybrid.Record (Fin n)) → List Entry
  | d::ds,x::xs => entryOf R s r d x :: rowOf R s r ds xs
  | _,_ => []

theorem row_mem (R : Finset (Fin n)) (ok : schema P r q f s ds A xs)
    (allow : strict P r q f s ds A xs) :
    rowOf R s r ds xs ∈ _root_.Uniform2754.CarrierSlot.paths (schedule P r q f s) ds A.card := by
  induction ds generalizing xs A with
  | nil =>
    cases xs with
    | nil => exact List.mem_cons_self
    | cons => simp [schema] at ok
  | cons d ds ih =>
    cases xs with
    | nil => simp [schema] at ok
    | cons x xs =>
      rw [schema] at ok
      rw [strict] at allow
      have mem := ih ok.2 allow.2
      rw [record_size R ok.1] at mem
      rw [_root_.Uniform2754.CarrierSlot.paths]
      exact List.mem_flatMap.mpr ⟨_,record_mem R ok.1 allow.1,List.mem_map.mpr ⟨_,mem,rfl⟩⟩

theorem row_details (R : Finset (Fin n)) (ok : schema P r q f s ds A xs) :
    let ys := rowOf R s r ds xs
    ys.map Entry.layout = xs.map sketch ∧
    rowParts ys = partsOf R (stamps s r ds xs) ∧ (ys.map Entry.ticket).prod = chargeList s ds xs := by
  induction ds generalizing A xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons => simp [schema] at ok
  | cons d ds ih =>
    cases xs with
    | nil => simp [schema] at ok
    | cons x xs =>
      rw [schema] at ok
      obtain ⟨lay,parts,cost⟩ := ih ok.2
      refine ⟨congrArg (List.cons (sketch x)) lay,?_,congrArg (x.cost s d * ·) cost⟩
      change partsOf R (x.stamps s r d) ++ rowParts (rowOf R s r ds xs) =
        partsOf R (stamps s r (d::ds) (x::xs))
      rw [parts,stamps]
      simp only [partsOf,List.map_append]

#print axioms row_mem
#print axioms row_details
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
