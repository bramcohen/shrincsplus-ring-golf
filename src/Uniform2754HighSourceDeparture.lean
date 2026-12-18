import Uniform2754HighSourceFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

abbrev Mode (i : ℕ) := Option (Option (Fin i × Bool))
def time {i : ℕ} : Mode i → ℕ
  | some (some (j,_)) => j.val+1
  | _ => i+1
def gap {i : ℕ} : Mode i → ℤ
  | some (some (_,true)) => 1
  | _ => -1

def follows (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  ∀ j ≤ t, (Event.path k y).site j=(Event.path k x).site j

def track (k : Fin 3) (x : Ticket) (i : ℕ) (m : Mode i) (y : Ticket) :=
  match m with
  | none => Event.owner k y ≠ Event.owner k x
  | some none => follows k x y (i+1) ∧ Event.digits y i < Event.digits x i
  | some (some (j,b)) => follows k x y j.val ∧
      (releaseFrame (Event.path k x) i (j.val+1)).atSite 0 ((Event.path k y).site (j.val+1))
        (if b then 1 else -1)

variable (k : Fin 3) (x y : Ticket) (i : ℕ)
theorem nearDeparture (j : ℕ) (same : (Event.path k y).site j=(Event.path k x).site j)
    (diff : (Event.path k y).site (j+1)≠(Event.path k x).site (j+1)) :
    ∃ b : Bool, (releaseFrame (Event.path k x) i (j+1)).atSite 0
      ((Event.path k y).site (j+1)) (if b then 1 else -1) := by
  have d : (Event.path k y).dir j ≠ (Event.path k x).dir j := by
    intro h
    apply diff
    rw [Path.follows,Path.follows,same,h]
  refine ⟨if !(Event.path k x).dir i then (Event.path k x).dir j else (Event.path k y).dir j,?_⟩
  unfold releaseFrame FrameOf.atSite Geometry.same
  dsimp only
  rw [Path.follows,Path.follows,same]
  cases hx : (Event.path k x).dir j <;> cases hy : (Event.path k y).dir j <;>
    cases b : (Event.path k x).dir i <;>
    simp [hx,hy,orient,step,size] at d ⊢

theorem departure (same : Event.owner k y=Event.owner k x) (u : ℕ) (hu : u ≤ i)
    (diff : (Event.path k y).site u≠(Event.path k x).site u) :
    ∃ m : Mode i, track k x i m y := by
  let p := fun j => (Event.path k y).site j ≠ (Event.path k x).site j
  have nz : ∃ j, p j := ⟨u,diff⟩
  have h := Nat.find_spec nz
  have limit := Nat.find_min' nz (show p u from diff)
  have zero : ¬p 0 := fun e => e (Fin.ext (congrArg (@Fin.val (Event.width k)) same))
  have pos : 0 < Nat.find nz := by
    by_contra! z
    rw [show Nat.find nz=0 by omega] at h
    contradiction
  let j := Nat.find nz-1
  have past : follows k x y j := by
    intro l hl
    exact not_ne_iff.mp (Nat.find_min nz (by unfold j at hl;omega))
  have q : p (j+1) := by rw [show j+1=Nat.find nz by unfold j;omega];exact h
  obtain ⟨b,e⟩ := nearDeparture k x y i j (past j le_rfl) q
  exact ⟨some (some (⟨j,by unfold j;omega⟩,b)),past,e⟩

theorem trackExists {n : ℕ} (a : Bucket n) (deep : deepAt i k n a x)
    (l : Fin n) : ∃ m : Mode i, track k x i m (a l) := by
  by_cases same : Event.owner k (a l)=Event.owner k x
  · by_cases g : follows k x (a l) i
    · have matchDir : (Event.path k (a l)).dir i=(Event.path k x).dir i := by
        by_contra z
        have q : (Event.path k (a l)).dir i = !((Event.path k x).dir i) := by
          revert z
          cases (Event.path k (a l)).dir i <;> cases (Event.path k x).dir i <;> decide
        apply deep.2.2.1
        left
        refine ⟨l,?_⟩
        change (Event.path k (a l)).site (i+1)=Sibling (Event.path k x) i
        rw [Path.follows,g i le_rfl,q]
        rfl
      refine ⟨some none,?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl|h
        · rw [Path.follows,Path.follows,g i le_rfl,matchDir]
        exact g j (by omega)
      apply lt_of_not_ge
      intro z
      apply deep.2.2.1
      right
      refine ⟨l,?_,z⟩
      change step ((Event.path k (a l)).site i) (!((Event.path k (a l)).dir i))=Sibling (Event.path k x) i
      rw [g i le_rfl,matchDir]
      rfl
    unfold follows at g
    push Not at g
    obtain ⟨u,b,d⟩ := g
    exact departure k x (a l) i same u b d
  exact ⟨none,same⟩
#print axioms trackExists
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
