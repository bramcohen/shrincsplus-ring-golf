import Uniform2754HighSourceOrderedEventOrdTransferLayout

/-! The children avoid roots and no prescribed mark can have hidden
copies. Two children per slot suffice as a finite support cutoff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace RequestForest
open ForestMass

variable (R : ℕ → Slice) (P : Finset Pin) (t : ℕ)

def Safe (m : ℕ) (y : RequestRow) : Prop :=
  (∀ i ∈ R (t+1), i ∉ y.marks) ∧
  (∀ i, i ∈ R (t+1) ∨ (t+1,i) ∈ P → y.hidden i = 0) ∧
  ∀ i, y.hidden i ≤ m

theorem Safe.mono {R : ℕ → Slice} {P : Finset Pin} {t m n : ℕ} {y : RequestRow}
    (h : Safe R P t m y) (hm : m ≤ n) : Safe R P t n y :=
  ⟨h.1,h.2.1,fun i => (h.2.2 i).trans hm⟩

theorem take_safe {m : ℕ} {x c : Site} {y z : RequestRow}
    (hy : Safe R P t m y) (hz : z ∈ takeChild R P t x c y) :
    Safe R P t (m+1) z := by
  by_cases hr : c ∈ R (t+1)
  · simp [takeChild,hr] at hz
  rw [takeChild,if_neg hr] at hz
  rcases List.mem_append.mp hz with h|h
  · split at h
    · contradiction
    next hp =>
      obtain rfl := List.mem_singleton.mp h
      refine ⟨hy.1,?_,?_⟩
      · intro i hi
        have hn : i ≠ c := by rintro rfl; exact hi.elim hr hp
        simp [hide,hn,hy.2.1 i hi]
      · intro i
        simp only [hide]
        have := hy.2.2 i
        split <;> omega
  · split at h
    · split at h
      · contradiction
      · obtain rfl := List.mem_singleton.mp h
        refine ⟨?_,hy.2.1,fun i => (hy.2.2 i).trans (Nat.le_succ _)⟩
        intro i hi hmem
        exact (hy.1 i hi) ((mem_insert.mp hmem).resolve_left (by rintro rfl; contradiction))
    · contradiction

theorem fork_safe {m : ℕ} {x : Site} {r : Bool} {y z : RequestRow}
    (hy : Safe R P t m y) (hz : z ∈ takeFork R P t x r y) :
    Safe R P t (m+2) z := by
  simp only [takeFork,List.mem_append,List.mem_flatMap] at hz
  rcases hz with ((h|h)|h)|⟨w,hw,hz⟩
  · split at h
    · contradiction
    · obtain rfl := List.mem_singleton.mp h
      exact hy.mono (by omega)
  · exact (take_safe R P t hy h).mono (Nat.le_succ _)
  · exact (take_safe R P t hy h).mono (Nat.le_succ _)
  · exact take_safe R P t (take_safe R P t hy hw) hz

theorem enum_safe (s : List (Site × Bool)) {y : RequestRow} (hy : y ∈ enumerateRows R P t s) :
    Safe R P t (2*s.length) y := by
  induction s generalizing y with
  | nil =>
    simp only [enumerateRows,List.mem_singleton] at hy
    subst y
    simp [Safe,pureWord]
  | cons p s ih =>
    obtain ⟨x,r⟩ := p
    rw [enumerateRows] at hy
    obtain ⟨w,hw,hy⟩ := List.mem_flatMap.mp hy
    rw [List.length_cons,Nat.mul_succ]
    exact fork_safe R P t (ih hw) hy

theorem route_separated {x y : RequestRow} (hy : y ∈ routes R P t x)
    (hs : ∀ i, (t+1,i) ∈ P ↔ i ∈ y.marks) :
    Separated (R (t+1)) y ∧ ∀ i, y.hidden i ≤ 2*(slots (R t) x).length := by
  have h := enum_safe R P t (slots (R t) x) hy
  exact ⟨⟨h.1,fun i hi => h.2.1 i (hi.imp_right (hs i).mpr)⟩,h.2.2⟩

#print axioms route_separated
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
