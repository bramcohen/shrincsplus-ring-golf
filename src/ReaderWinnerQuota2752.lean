import ReaderUpperEditCount2752
import Mathlib.Data.Fintype.EquivFin

/-! Count the slots available for each accepted old answer. See ReaderWinnerQuota2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {W A : Type} [Fintype W] [Fintype A] [Nonempty A]
    (offer hit : W → Prop) (accepted : Finset A)

def WinnerQuota : Prop :=
  let s := univ.filter offer
  (s.filter hit).card ≤ accepted.card * (s.card / Fintype.card A)

theorem quota_of_winner_edits (edits : WinnerEdits offer hit accepted) :
    WinnerQuota offer hit accepted := by
  let s := univ.filter offer
  let H := s.filter hit
  obtain ⟨old,move,recover,valid⟩ := edits
  have row (w : W) (hw : w ∈ H) := valid w
    (mem_filter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
  have partition : H.card = ∑ a ∈ accepted, (H.filter fun w => old w = a).card :=
    card_eq_sum_card_fiberwise (f := old) (s := H) (t := accepted) (fun w hw => (row w hw).1)
  change H.card ≤ accepted.card * (s.card / Fintype.card A)
  rw [partition]
  refine le_trans (b := ∑ _a ∈ accepted, s.card / Fintype.card A) ?_ (le_of_eq (by
    simp [nsmul_eq_mul]))
  refine sum_le_sum fun a _ => ?_
  apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
  let fiberRows := H.filter fun w => old w = a
  let send := fun p : W × A => move p.1 p.2
  have spec (p : W × A) (hp : p ∈ fiberRows ×ˢ (univ : Finset A)) :
      send p ∈ s ∧ recover (send p) a = p := by
    obtain ⟨hw,eq⟩ := mem_filter.mp (mem_product.mp hp).1
    obtain ⟨live,back⟩ := (row p.1 hw).2 p.2
    exact ⟨mem_filter.mpr ⟨mem_univ _,live⟩,eq ▸ back⟩
  have count : (fiberRows ×ˢ (univ : Finset A)).card ≤ s.card := by
    refine card_le_card_of_injOn send (fun p hp => (spec p hp).1) ?_
    intro p hp q hq same
    rw [← (spec p hp).2, ← (spec q hq).2, same]
  rw [card_product,card_univ] at count
  exact count

theorem winner_edits_of_quota (bound : WinnerQuota offer hit accepted) :
    WinnerEdits offer hit accepted := by
  let s := univ.filter offer
  let H := s.filter hit
  let n := s.card / Fintype.card A
  have slots : Fintype.card (↥H) ≤ Fintype.card (↥accepted × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    exact bound
  have space : Fintype.card (Fin n × A) ≤ Fintype.card (↥s) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact Nat.div_mul_le_self _ _
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le slots
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le space
  let send : ↥H × A → W × A :=
    fun p => ((place ((tag p.1).2,p.2)).val,(tag p.1).1.val)
  have inj : Function.Injective send := by
    intro p q eq
    have both : ((tag p.1).2,p.2) = ((tag q.1).2,q.2) :=
      place.injective (Subtype.ext (congrArg Prod.fst eq))
    have same : tag p.1 = tag q.1 :=
      Prod.ext (Subtype.ext (congrArg Prod.snd eq)) (congrArg Prod.fst both)
    have second := congrArg Prod.snd both
    exact Prod.ext (tag.injective same) second
  let original := fun p : ↥H × A => (p.1.val,p.2)
  let undo := Function.extend send original id
  let old := fun w : W => if h : w ∈ H then (tag ⟨w,h⟩).1.val else Classical.choice (inferInstance : Nonempty A)
  let move := fun (w : W) (t : A) =>
    if h : w ∈ H then (place ((tag ⟨w,h⟩).2,t)).val else w
  refine ⟨old,move,fun w a => undo (w,a),?_⟩
  intro w live won
  have h : w ∈ H := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,won⟩
  have key : old w = (tag ⟨w,h⟩).1.val := dif_pos h
  rw [key]
  refine ⟨(tag ⟨w,h⟩).1.property,?_⟩
  intro t
  have moved : move w t = (place ((tag ⟨w,h⟩).2,t)).val := dif_pos h
  rw [moved]
  exact ⟨(mem_filter.mp (place ((tag ⟨w,h⟩).2,t)).property).2,
    inj.extend_apply original id (⟨w,h⟩,t)⟩

theorem winner_edits_iff_quota : WinnerEdits offer hit accepted ↔ WinnerQuota offer hit accepted :=
  ⟨quota_of_winner_edits offer hit accepted, winner_edits_of_quota offer hit accepted⟩

#print axioms quota_of_winner_edits
#print axioms winner_edits_of_quota
#print axioms winner_edits_iff_quota
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
