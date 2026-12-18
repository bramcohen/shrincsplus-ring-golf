import Uniform2754ChainRepairGapQuiet
import Uniform2754ChainRepairGapArchive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u}
    {w : Path} {S A T : Finset X} {M : ℚ} {g : Status} {r : Choice}
def stop (b : ℕ) : Status → ℕ
  | .pending => 0
  | .centered => 4*b
  | .released c i .. => 4*c+i+1

def Closed (p : X → Path) (A : Finset X) (d : ℕ) :=
  ∀ x∈A,∀ y,Prefix d (p x) (p y) → y∈A

theorem shelf.depth (e : shelf p key w S A b M g) : stop b g ≤ 4*b := by
  obtain ⟨_,_,c,l,_,z⟩ := e
  cases g with
  | centered => exact le_rfl
  | pending => exact Nat.zero_le _
  | released a i rad tag =>
    have h := z.2.2.1
    have m := z.2.2.2.1
    simp only [stop]
    omega

theorem shelf.span (e : shelf p key w S A b M g) (old : Closed p A (stop b g))
    (sub : T⊆S) (ne : T.Nonempty) (fit : ∀ x∈T,Choice.Matches (p x) w (4*b) r)
    (mark : Bool) :
    Closed p (extend p w A b r) (stop (b+1) (g.after b r mark)) := by
  obtain ⟨x,hx⟩ := ne
  have v := Choice.valid (fit x hx)
  by_cases h : r.shape=.dark
  · have t := (current w b (fit x hx).1).1.symm.trans (e.2.1 x (sub hx))
    rw [←Choice.outset (fit x hx),h] at t
    have o : g.live ≠ true := fun a => Bool.false_ne_true (t.mpr a)
    rw [extend,if_pos h,Status.after,if_pos h]
    cases g <;> first | exact old | contradiction
  have new : stop (b+1) (g.after b r mark)=4*b+r.shape.finalBit := by
    rw [Status.after,if_neg h]
    have d := Run.span v h
    split
    · rename_i a
      rw [(liveStop v a).1,stop]
      omega
    rw [stop]
    omega
  rw [new,extend,if_neg h]
  intro a m y z
  obtain ⟨ha,hf⟩ := mem_filter.mp m
  have d := e.depth
  exact mem_filter.mpr ⟨old _ ha y ⟨fun t h => z.1 t (by omega),
    fun t h => z.2 t (by omega)⟩,sameRun hf z⟩
#print axioms shelf.span
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
