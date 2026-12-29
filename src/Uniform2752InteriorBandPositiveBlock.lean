import Uniform2752InteriorBandPositiveFlag

/-! No extra positivity hypotheses on the block inputs are
needed. Each insertion and each fold preserve nonnegativity. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section

theorem push {V : QFlags} {v : QVec} (h : flags V) (p : vec v) (f : ℕ) :
    flags (V ++ [(f,v)]) := by
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact h _ m
  obtain rfl := List.mem_singleton.mp m
  exact p

theorem add {Z : QChanges} (z : pending Z) {v : QVec} (p : vec v) (d f : ℕ) :
    pending (qaddChange Z d f v) := by
  rw [qaddChange]
  split
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    split
    · exact push (z _ hy) p f
    exact z _ hy
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact z _ m
  obtain rfl := List.mem_singleton.mp m
  exact push (V := []) (by simp [flags]) p f

def state (st : QFlags × QChanges) := flags st.1 ∧ pending st.2

theorem block (den front : ℕ) {st : QFlags × QChanges} (ok : state st) (B : BlockIn) :
    state (qblockStep den front st B) := by
  unfold qblockStep
  refine List.foldlRecOn (motive := state) _ _ (by simp [state,flags,pending]) ?_
  intro acc h fi _
  obtain ⟨plain,extras⟩ := flag ok.1 ok.2 den front B.first fi
  refine ⟨push h.1 plain fi.f,?_⟩
  exact List.foldlRecOn (motive := pending) _ _ h.2
    fun _ z x hx => add z (extras x hx) x.1 fi.f

theorem start (v : Vec) : vec (qvec v) := by
  intro c
  rw [qvec,qat,List.getD,List.getElem?_map]
  cases v[c]? with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some p => exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩

theorem blocks (den front : ℕ) (bs : List BlockIn) (T0 T4 : Vec) :
    state (bs.foldl (qblockStep den front) ([(0,qvec T0),(4,qvec T4)],[])) := by
  refine List.foldlRecOn (motive := state) _ _ ?_ (fun _ h B _ => block den front h B)
  refine ⟨?_,by simp [pending]⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact start _
  exact start _

#print axioms blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
