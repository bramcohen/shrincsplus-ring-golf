import Uniform2754ChainRepairSixShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
attribute [local irreducible] lines active
abbrev ScriptPrice := List Wide.Ticket → ℚ
def extras (s : ℕ) (d : Fin 4) (g : ℕ) (f : ScriptPrice) (p : Choice) :=
  if g≤gap s d p then f [issue d p] else
    ∑ t∈active s d,f [issue d p,issue d t]

def full (s : ℕ) (d : Fin 4) (g : ℕ) (f : ScriptPrice) :=
  f (if g=0 then [] else [fringe d]) +
    (if g=0 then 0 else ∑ p∈active s d,extras s d g f p)

theorem extraNN {d : Fin 4} {g : ℕ} {f : ScriptPrice} (p : Choice)
    (low : ∀ x,0≤f x) : 0≤extras s d g f p := by
  unfold extras
  split
  · exact low _
  exact sum_nonneg fun _ _ => low _

theorem oneRow {d : Fin 4} {g : ℕ} {x : List Wide.Ticket} (h : present s d g x)
    (f : ScriptPrice) (low : ∀ x,0≤f x) : f x ≤ full s d g f := by
  rw [full]
  rcases h with rfl | ⟨l,p,m,e⟩
  · apply le_add_of_nonneg_right
    split
    · exact le_rfl
    exact sum_nonneg fun t _ => extraNN t low
  rw [if_neg (by omega : g≠0),if_neg (by omega : g≠0)]
  refine le_add_of_nonneg_of_le (low _) (le_trans ?_ (single_le_sum
    (f:=extras s d g f) (fun t _ => extraNN t low) m))
  unfold extras
  rcases e with ⟨u,rfl⟩|⟨u,t,a,rfl⟩
  · rw [if_pos u]
  rw [if_neg (by omega : ¬g≤gap s d p)]
  exact single_le_sum (f:=fun r => f [issue d p,issue d r]) (fun _ _ => low _) a

theorem fullSum {I : Type} (D : Finset I) (s : ℕ) (d : Fin 4) (g : ℕ) (f : I → ScriptPrice) :
    (∑ i∈D,full s d g (f i)) = full s d g (fun x => ∑ i∈D,f i x) := by
  simp only [full,sum_add_distrib]
  by_cases e : g=0
  · simp [e]
  simp only [e,if_false]
  apply congrArg (_ + ·)
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases y : g≤gap s d p
  · simp [extras,y]
  simp only [extras,y,if_false]
  rw [sum_comm]

theorem enlarge (s : ℕ) (d : Fin 4) (g : ℕ) (f : ScriptPrice) (p : ∀ x,0≤f x) :
    (∑ x∈lines s d g,f x) ≤ full s d g f := by
  let v (x : List Wide.Ticket) : ScriptPrice := fun y => if x=y then f y else 0
  have a (x : List Wide.Ticket) (h : x∈lines s d g) : f x ≤ full s d g (v x) := by
    have u (y) : 0≤v x y := by unfold v;split;exact p _;exact le_rfl
    simpa only [v,if_true] using oneRow (representLine h) (v x) u
  refine le_trans (sum_le_sum a) ?_
  rw [fullSum]
  have b (x : List Wide.Ticket) : (∑ i∈lines s d g,v i x)≤f x := by
    by_cases hx : x∈lines s d g
    · rw [sum_eq_single_of_mem x hx]
      · simp [v]
      exact fun i _ ne => by simp [v,ne]
    rw [sum_eq_zero]
    · exact p _
    intro i m
    have ne : i≠x := fun t => hx (t ▸ m)
    simp [v,ne]
  apply add_le_add (b _)
  by_cases e : g=0
  · simp [e]
  simp only [e,if_false]
  refine sum_le_sum fun t _ => ?_
  unfold extras
  split
  · exact b _
  exact sum_le_sum fun _ _ => b _
#print axioms enlarge
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

