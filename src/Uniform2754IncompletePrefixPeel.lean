import Uniform2754IncompletePrefixReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {g d l y : ℤ} {h c : ℕ} {s : Finset Spot} {need : Bool}

def valid (g : ℤ) (h : ℕ) (d : ℤ) (c : ℕ) (l y : ℤ) (need : Bool) (s : Finset Spot) :=
  s.card = c ∧ (need = true → ∃ z ∈ s, z.1+1 = h) ∧
    ∃ xs : List Spot, xs.toFinset = s ∧ Many.Steps (arcs g h) d (g*size h) l y xs

private theorem later {N : ℤ} {xs : List Spot} (tr : Many.Steps (arcs g h) d N l y xs) :
    ∀ z ∈ xs, l < (arcs g h).left z := by
  induction tr with
  | done => simp
  | take _ _ before join _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact before
    exact lt_trans (lt_of_lt_of_le before join) (ih _ m)

theorem peel (ok : valid g h d (c+1) l y need s) :
    ∃ z ∈ moves g h d l y, z ∈ s ∧
      valid g h d c (y+d) ((arcs g h).right z) (need && decide (z.1+1 ≠ h)) (s.erase z) := by
  obtain ⟨card,last,xs,rfl,tr⟩ := ok
  cases tr with
  | done => simp at card
  | @take _ _ z zs live allowed before join advance tail =>
    have fresh : z ∉ zs.toFinset := by
      intro hz
      exact (not_lt_of_ge join) (later tail _ (List.mem_toFinset.mp hz))
    rw [List.toFinset_cons,card_insert_of_notMem fresh] at card
    rw [List.toFinset_cons] at last ⊢
    refine ⟨z,mem_filter.mpr ⟨allowed,live,before,join,advance⟩,mem_insert_self ..,?_⟩
    rw [erase_insert fresh]
    refine ⟨Nat.succ.inj card,?_,zs,rfl,tail⟩
    intro e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨x,m,eq⟩ := last a
    exact ⟨x,(mem_insert.mp m).resolve_left (fun he => of_decide_eq_true b (he ▸ eq)),eq⟩

#print axioms peel
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
