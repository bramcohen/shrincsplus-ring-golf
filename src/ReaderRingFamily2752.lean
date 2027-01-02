import ReaderDeepDeskWords2752

/-! Preserve decoder presence separately from a missing answer.
See ReaderDeepDeskWords2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Channel Channel.Live
open scoped Classical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

variable {sz : Sizes} {K : Type} {n : ℕ}

def familyResponse (F : Family sz K) (es : History sz) (q : Query) (v : View (K × Coord)) :
    Option (Option (BitVec 256)) :=
  (F.decode q).map fun c => F.ans es c v

theorem gateOther_of_responses (F G : Fin n → Family sz K)
    (disF : FamDisj F) (disG : FamDisj G) (h g : Hash)
    (es fs : History sz) (q : Query) (v : View (K × Coord))
    (bg : h q = g q)
    (same : ∀ i, familyResponse (F i) es q v = familyResponse (G i) fs q v) :
    gateOther F h es q v = gateOther G g fs q v := by
  unfold gateOther
  cases first : gateAt F q with
  | some cell =>
    obtain ⟨i,c⟩ := cell
    have left : (F i).decode q = some c := gateAt_some F first
    have eq := same i
    unfold familyResponse at eq
    rw [left] at eq
    cases right : (G i).decode q with
    | none => rw [right] at eq; contradiction
    | some d =>
      rw [right] at eq
      rw [gateAt_of_decode G disG right]
      exact Option.some.inj eq
  | none =>
    cases second : gateAt G q with
    | none => exact congrArg some bg
    | some cell =>
      obtain ⟨i,c⟩ := cell
      have right : (G i).decode q = some c := gateAt_some G second
      have eq := same i
      unfold familyResponse at eq
      rw [right] at eq
      cases left : (F i).decode q with
      | none => rw [left] at eq; contradiction
      | some d =>
        have hit := gateAt_of_decode F disF left
        rw [first] at hit
        contradiction

#print axioms gateOther_of_responses

namespace Population.Nonce.Installed.Menu
open CappedWriter (size)
open Uniform2754.Calls.Wire (Ring)

variable {V : Type} (d e : Menu V) (S : Loc → BitVec 256) (h g : Hash)
    (es fs : History size) (q : Query) (v : View (Empty × Coord))

theorem ring_recorded_response :
    familyResponse (d.four S h 2) es q v =
      if q ∈ (d.R S h).cells then
        some (if d.recorded q then some (h q) else none)
      else none := by
  change ((@dite _ (q ∈ (d.R S h).cells) (Classical.propDecidable _)
    (fun hq => some (⟨q,hq⟩ : {p // p ∈ (d.R S h).cells})) (fun _ => none)).map
      (fun c => @ite _ (d.recorded c.1) (Classical.propDecidable _) (some (h c.1)) none)) = _
  by_cases mem : q ∈ (d.R S h).cells
  · rw [dif_pos mem, if_pos mem] <;> rfl
  · rw [dif_neg mem, if_neg mem] <;> rfl

theorem ring_upper_absent (low : q.2.toNat % 256 = 231) :
    familyResponse (d.four S h 3) es q v = none := by
  have off : q ∉ (d.upper h).cells :=
    fun mem => Physical.no_ring (Physical.actualUpper d.keep) (d.rawUpper h) q mem low
  have absent : (d.four S h 3).decode q = none := by
    change (@dite _ (q ∈ (d.upper h).cells) (Classical.propDecidable _)
      (fun hq => some (⟨q,hq⟩ : {p // p ∈ (d.upper h).cells})) (fun _ => none)) = none
    exact dif_neg off
  unfold familyResponse
  rw [absent] <;> rfl

theorem ring_other_of_cells (low : q.2.toNat % 256 = 231)
    (bg : h q = g q)
    (mid : (d.M h).decode q = (e.M g).decode q)
    (quarter : ∀ r : Ring, (d.Q S h).decode q = some r →
      (d.Q S h).ans (d.release h) es r = (e.Q S g).ans (e.release g) fs r)
    (middle : ∀ r : Ring, (d.M h).decode q = some r →
      (d.M h).ans d.hidden es r = (e.M g).ans e.hidden fs r)
    (record : q ∈ (d.R S h).cells → (d.recorded q ↔ e.recorded q)) :
    gateOther (d.four S h) h es q v = gateOther (e.four S g) g fs q v := by
  have sameQ : (d.Q S h).decode q = (e.Q S g).decode q := rfl
  apply gateOther_of_responses _ _ (d.disjoint S h) (e.disjoint S g) _ _ _ _ _ _ bg
  intro i
  fin_cases i
  · change ((d.Q S h).decode q).map ((d.Q S h).ans (d.release h) es) =
      ((e.Q S g).decode q).map ((e.Q S g).ans (e.release g) fs)
    rw [← sameQ]
    cases hit : (d.Q S h).decode q with
    | none => rfl
    | some r => exact congrArg some (quarter r hit)
  · change ((d.M h).decode q).map ((d.M h).ans d.hidden es) =
      ((e.M g).decode q).map ((e.M g).ans e.hidden fs)
    rw [← mid]
    cases hit : (d.M h).decode q with
    | none => rfl
    | some r => exact congrArg some (middle r hit)
  · have mem : q ∈ (d.R S h).cells ↔ q ∈ (e.R S g).cells := by
      unfold R
      rw [Physical.mem_recorded, Physical.mem_recorded]
      unfold Physical.recordedCell
      rw [sameQ, mid]
    rw [ring_recorded_response, ring_recorded_response]
    by_cases hd : q ∈ (d.R S h).cells
    · simp only [if_pos hd, if_pos (mem.mp hd), record hd, bg]
    · rw [if_neg hd, if_neg (mt mem.mpr hd)]
  · rw [ring_upper_absent d S h es q v low, ring_upper_absent e S g fs q v low]

#print axioms ring_recorded_response
#print axioms ring_upper_absent
#print axioms ring_other_of_cells
end Population.Nonce.Installed.Menu
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
