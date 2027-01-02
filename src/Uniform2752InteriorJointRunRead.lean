import Uniform2752InteriorJointTokenLive

/-! JointRunRead2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)
open Uniform2752InteriorBandCore.Exact (live)
variable (a : Bucket q) (r : Ticket) (t : ℕ)
local notation "B" => BlockNames k a r t

theorem runRead (u : B) (w : Fin 16) :
    Padded k a r t u w ↔ ∀ d ≤ 4, live (bornAt k a r t u) w d = true ↔
      blockLabel k a r t u ∈ centersAt k a r (t+d) := by
  refine ⟨fun h => liveCenter k a r t u w h,?_⟩
  intro h d hd cur
  have now := (h d hd.le).mpr cur
  have early : bornAt k a r t u ≤ d := (of_decide_eq_true now).1
  have ne : bornAt k a r t u ≠ d+1 := by omega
  have next := h (d+1) hd
  rw [liveNext _ _ d hd,or_iff_right ne,and_iff_right now,Nat.add_succ,
    stepTurn k a r (t+d) _ cur] at next
  exact next

def runCode {X : Type} (birth : X → ℕ) (z : X → Fin 16) (x : X) (d : Fin 5) : Prop :=
  live (birth x) (z x) d.val = true

def centerCode (u : B) (d : Fin 5) : Prop :=
  blockLabel k a r t u ∈ centersAt k a r (t+d.val)

theorem readAll (z : B → Fin 16) :
    (∀ u, Padded k a r t u (z u)) ↔ runCode (bornAt k a r t) z = centerCode k a r t := by
  constructor
  · intro h
    funext u d
    exact propext ((runRead k a r t u _).mp (h u) d.val (by omega))
  intro eq u
  apply (runRead k a r t u _).mpr
  intro d hd
  exact Iff.of_eq (congrFun (congrFun eq u) ⟨d,by omega⟩)

theorem profileCharge {I X : Type} [Fintype I] (code : I → X)
    (inj : Function.Injective code) (x : X) (p : ℚ) :
    (∑ i, if code i = x then p else 0) = if x ∈ Set.range code then p else 0 := by
  by_cases h : x ∈ Set.range code
  · rw [if_pos h]
    obtain ⟨i,rfl⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => if_neg (inj.ne ne)),if_pos rfl]
  rw [if_neg h]
  exact sum_eq_zero fun i _ => if_neg (fun e => h ⟨i,e⟩)

#print axioms runRead
#print axioms readAll
#print axioms profileCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
