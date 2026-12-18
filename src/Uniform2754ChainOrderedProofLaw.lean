import Uniform2754ChainOrderedProofForce
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

def len (g d : ℕ) := min g (d+1)
def accepts (j g d : ℕ) (r : Ticket) := pattern j d (len g d) r

theorem someStop (j g : ℕ) (r : Ticket) :
    ∃ d ∈ range (g+1), accepts j g d r := by
  have h : ∃ d, d=g ∨ Event.turn r (j+1+d) = Event.turn r j := ⟨g,Or.inl rfl⟩
  let d := Nat.find h
  have u : d ≤ g := Nat.find_min' h (.inl rfl)
  refine ⟨d, mem_range.mpr (by omega), ?_⟩
  intro b hb
  unfold len at hb
  constructor
  · intro e
    have le : d ≤ b := Nat.find_min' h (.inr e)
    omega
  intro be; subst b
  have dh : d=g ∨ Event.turn r (j+1+d)=Event.turn r j := Nat.find_spec h
  exact dh.resolve_left (by omega)

theorem uniqueStop {j g d e : ℕ} {r : Ticket} (hd : d ≤ g) (he : e ≤ g)
    (a : accepts j g d r) (b : accepts j g e r) : d=e := by
  rcases lt_trichotomy d e with l|l|l
  · exact ((b d (by unfold len;omega)).mp ((a d (by unfold len;omega)).mpr rfl))
  · exact l
  exact ((a e (by unfold len;omega)).mp ((b e (by unfold len;omega)).mpr rfl)).symm

def stopped (j g : ℕ) (F : Ticket → ℚ) :=
  ∑ d ∈ range (g+1), avg (fun r => F (force j d (len g d) r)) / 2^(len g d)

theorem stopped_eq (j g : ℕ) (F : Ticket → ℚ) (h : j+1+g ≤ 46) :
    stopped j g F = avg F := by
  have aux (d : ℕ) : avg (fun r => F (force j d (len g d) r)) / 2^(len g d) =
      avg (fun r => if accepts j g d r then F r else 0) := by
    unfold avg
    rw [←resample _ _ _ F (by unfold len;omega),keep,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]
    rfl
  unfold stopped
  simp_rw [aux,avg]
  rw [←sum_div,sum_comm]
  refine congrArg (fun v : ℚ => v / Fintype.card Ticket) ?_
  apply sum_congr rfl
  intro r _
  obtain ⟨d,hd,a⟩ := someStop j g r
  rw [sum_eq_single_of_mem d hd,if_pos a]
  intro e he ne
  exact if_neg fun b => ne (uniqueStop (Nat.le_of_lt_succ (mem_range.mp he))
    (Nat.le_of_lt_succ (mem_range.mp hd)) b a)
#print axioms stopped_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
