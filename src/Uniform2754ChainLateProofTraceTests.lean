import Uniform2754ChainLateProofTraceMass
import Uniform2754ChainLateProofExchange

/-! Rank tests implied by the retained and restarted sets alone.
Two simultaneous restarts are necessary for an immediate pair.
A sole restart that joins the center must have passed its digit test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

theorem pairSize (plan : admissibleStops k x y a r) (d : Fin j) {p : Bool → Fin n}
    (hp : a d = .inr p) : 1 < (restart k x y a (d.val+1)).card := by
  obtain ⟨ne,h⟩ := pairRestart plan d hp
  exact one_lt_card.mpr ⟨p false,(h false).2,p true,(h true).2,ne⟩

theorem soleUse (plan : admissibleStops k x y a r) (d : Fin j) {i : Fin n}
    (mem : i ∈ restart k x y a d.val) (small : (restart k x y a d.val).card ≤ 1) :
    ∃ u, a d = .inl (i,u) := by
  have w := (mem_filter.mp mem).2.1
  generalize eq : d.val+1 = t at w
  cases w with
  | single t u e =>
    have he : d = t := Fin.ext (by omega)
    exact ⟨u,he.symm ▸ e⟩
  | double t p z e _ =>
    have big := pairSize plan t e
    rw [show t.val+1 = d.val by omega] at big
    exact (Nat.not_le_of_lt big small).elim

theorem joinTest (plan : admissibleStops k x y a r) (d : Fin j) {i : Fin n}
    (mem : i ∈ restart k x y a d.val) (small : (restart k x y a d.val).card ≤ 1)
    (join : i ∈ retained k x y a (d.val+1)) : Event.digits x d.val ≤ Event.digits (y i) d.val := by
  obtain ⟨u,h⟩ := soleUse plan d mem small
  have obs := plan.1 d
  rw [h,positiveAt] at obs
  apply obs.2
  cases u
  · rfl
  · have bad : (Event.path k x).site (d.val+1) = Sibling (Event.path k x) d.val :=
      (mem_filter.mp join).2.2.symm.trans obs.1
    rw [Path.follows,Sibling] at bad
    exact (stepDiff _ _ bad).elim

def needsPass (z : Trace n j) (d : Fin j) :=
  (z d.castSucc).2 = ∅ ∧ (z d.castSucc).1 ⊆ (z d.succ).1 ∧ (z d.succ).2.card ≤ 1

def tests (z : Trace n j) (u : Ranks (Fin n)) :=
  let helper := fun i => Paths.ordinary (fun b => u.1 b i)
  let target := Paths.ordinary u.2
  (∀ i ∈ (z (Fin.last j)).1, helper i j < target j) ∧
  (∀ d, needsPass z d → ∃ i ∈ (z d.castSucc).1, target d.val ≤ helper i d.val) ∧
  (∀ d : Fin j, (z d.castSucc).2.card ≤ 1 →
    ∀ i ∈ (z d.castSucc).2, i ∈ (z d.succ).1 → target d.val ≤ helper i d.val)

theorem encodeTests (plan : admissibleStops k x y a r) :
    tests (encode k x y a) (oldRanks k x y) := by
  refine ⟨fun _ h => (finalCenter plan h).2,?_,?_⟩
  · intro d h
    obtain ⟨empty,stay,few⟩ := h
    rcases service plan d empty with ⟨p,hp⟩ | ⟨i,hi,pass⟩
    · exact (Nat.not_le_of_lt (pairSize plan d hp) few).elim
    · exact ⟨i,hi,pass.resolve_left (not_not.mpr (stay hi))⟩
  · intro d small i mem stay
    exact joinTest plan d mem small stay

theorem realizedTests {p : Profile} {z : Trace n j} {s : Finset (Fin n)}
    (ok : realizes k x y p z s) : tests z (oldRanks k x y) := by
  obtain ⟨a,h,e⟩ := ok.2.2
  rw [←e]
  exact encodeTests h

#print axioms realizedTests
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
