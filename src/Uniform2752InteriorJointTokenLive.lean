import Uniform2752InteriorJointBlockNames
import Uniform2752InteriorJointRankAtoms

/-! JointTokenLive2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Helpers
open Uniform2752InteriorBandCore.Exact (live)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
theorem liveNext (s : Nat) (w : Fin 16) (d : Nat) (lt : d < 4) :
    live s w (d+1) = true ↔
      s = d+1 ∨ live s w d = true ∧ w.val.testBit d = false := by
  simp only [live,decide_eq_true_eq]
  constructor
  · rintro ⟨le,bits⟩
    by_cases e : s = d+1
    · exact Or.inl e
    exact Or.inr ⟨⟨by omega,fun i hi small => bits i hi (by omega)⟩,
      bits ⟨d,lt⟩ (by dsimp; omega) (by dsimp; omega)⟩
  rintro (rfl|⟨⟨le,bits⟩,last⟩)
  · exact ⟨Nat.le_refl _,fun i hi small => False.elim (by omega)⟩
  refine ⟨by omega,?_⟩
  intro i hi small
  by_cases e : i.val = d
  · rw [e,last]
  exact bits i hi (by omega)
#print axioms liveNext

variable {q : ℕ} (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ)

def bornAt : BlockNames k a r t → ℕ
  | .inl _ => 0
  | .inr p => p.1.val+1

theorem birthZero (u : BlockNames k a r t) :
    bornAt k a r t u = 0 ↔ blockLabel k a r t u ∈ centersAt k a r t := by
  constructor
  · rcases u with l|⟨i,l⟩
    · exact fun _ => l.property
    · simp [bornAt]
  intro mem
  have e : u = .inl ⟨_,mem⟩ := blockInjective k a r t rfl
  rw [e]
  rfl

theorem birthNext (u : BlockNames k a r t) (d : ℕ) (lt : d < 4) :
    bornAt k a r t u = d+1 ↔ blockLabel k a r t u ∈ arrive k a r (t+d) := by
  constructor
  · rcases u with l|⟨i,l⟩
    · simp [bornAt]
    intro e
    change i.val+1 = d+1 at e
    rw [← Nat.succ.inj e]
    exact l.property
  intro mem
  have e : u = .inr ⟨⟨d,lt⟩,⟨_,mem⟩⟩ := blockInjective k a r t rfl
  rw [e]
  rfl

theorem stepTurn (l : Fin q) (h : l ∈ centersAt k a r t) :
    l ∈ centersAt k a r (t+1) ↔ Event.turn (a l) t = Event.turn r t := by
  have eq := (mem_filter.mp h).2
  simp only [centersAt,mem_filter,mem_univ,true_and,moves,eq]
  cases Event.turn (a l) t <;> cases Event.turn r t <;> simp <;> omega

def Padded (u : BlockNames k a r t) (w : Fin 16) :=
  ∀ d < 4, blockLabel k a r t u ∈ centersAt k a r (t+d) →
    (w.val.testBit d = false ↔ Event.turn (a (blockLabel k a r t u)) (t+d) = Event.turn r (t+d))

theorem liveCenter (u : BlockNames k a r t) (w : Fin 16) (hw : Padded k a r t u w)
    (d : ℕ) (small : d ≤ 4) :
    live (bornAt k a r t u) w d = true ↔ blockLabel k a r t u ∈ centersAt k a r (t+d) := by
  induction d with
  | zero => simpa [live] using birthZero k a r t u
  | succ d ih =>
    rw [liveNext _ _ d small,birthNext k a r t u d small,ih (by omega),Sites.enter,
      Nat.add_succ,mem_sdiff]
    by_cases cur : blockLabel k a r t u ∈ centersAt k a r (t+d)
    · rw [hw d small cur,← stepTurn k a r (t+d) _ cur]
      simp [cur]
    · simp [cur]

#print axioms birthZero
#print axioms birthNext
#print axioms stepTurn
#print axioms liveCenter
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
