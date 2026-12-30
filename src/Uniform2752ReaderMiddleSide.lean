import Uniform2752ReaderInvariantLaw
import Uniform2752CoupledMiddle

/-! The first eligible middle operand is selected without consulting
the tested value. On a group with one fixed selection and an actual
hit, that hit supplies the candidate label for a constant blind probe. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable {D : Type} {sz : Sizes}

def selected (M : MData D) (hid : History sz → D → Prop) (es : History sz)
    (r : Ring) : Option (D × Lab) :=
  match M.kind r with
  | .unary => (M.selU r).map fun j => (j,r.x)
  | .half => if M.Elig hid es r false then some (M.sel r false,r.x)
      else if M.Elig hid es r true then some (M.sel r true,r.y) else none
  | .none => none

theorem selected_hit (M : MData D) (hid : History sz → D → Prop) (es : History sz)
    (r : Ring) (hit : M.Hit hid es r) :
    ∃ j, selected M hid es r = some (j,M.val j) := by
  unfold MData.Hit at hit
  unfold selected
  cases e : M.kind r <;> rw [e] at hit
  · obtain ⟨j,f,_,v⟩ := hit
    exact ⟨j,by simp [f,v]⟩
  · rcases hit with ⟨h,v⟩ | ⟨h,h',v⟩
    · exact ⟨M.sel r false,by simp [h,v]⟩
    · exact ⟨M.sel r true,by simp [h,h',v]⟩
  · exact False.elim hit

variable {W B : Type} [Fintype D] [DecidableEq D] [Fintype B]

theorem selected_law (s : Finset W) (event : W → Prop)
    (M : W → MData D) (hid : W → History sz → D → Prop)
    (es : W → History sz) (r : W → Ring)
    (E : D → Finset Label) (small : ∀ i, (E i).card ≤ 24)
    (obs : W → D → Label) (into : ∀ w ∈ s, obs w ∈ box E)
    (p : (D → Label) → B → Prop) (wt : B → ℚ) (fixed : Invariant E p)
    (counts : ∀ x ∈ box E, ((s.filter (fun w => obs w = x)).card : ℚ) =
      prior x * rest p wt x)
    (val : ∀ w ∈ s, ∀ j, (M w).val j = Uniform2754.Menu.Transport.encode (obs w j))
    (hit : ∀ w ∈ s, event w → (M w).Hit (hid w) (es w) (r w))
    (w : W) (hw : w ∈ s) (e : event w)
    (same : ∀ v ∈ s, event v →
      selected (M v) (hid v) (es v) (r v) = selected (M w) (hid w) (es w) (r w)) :
    MiddleLaw s event := by
  obtain ⟨j,hj⟩ := selected_hit _ _ _ _ (hit w hw e)
  refine MiddleLaw.of_invariant s event E small (fun _ => (j,obs w j))
    (fun _ _ _ _ _ _ => rfl) obs into p wt fixed counts ?_
  intro v hv ev
  obtain ⟨k,hk⟩ := selected_hit _ _ _ _ (hit v hv ev)
  have eq := (hk.symm.trans (same v hv ev)).trans hj
  obtain ⟨rfl,he⟩ := Prod.mk.inj (Option.some.inj eq)
  rw [val v hv _,val w hw _] at he
  exact Uniform2754.Menu.Transport.encode_eq.mp he

end
end Uniform2754.Compiler.Tape.ReaderService.Account
