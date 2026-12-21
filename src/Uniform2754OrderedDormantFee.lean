import Uniform2754OrderedDormant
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}


variable {cut d : ℕ}

variable {fee : ℕ → ℚ} {l : Lane} {k' : Fin n} {y : List (Record (Fin n))}
    {vs : List Visit} {a' : Seed}

def reserved (D : Finset Seed) (i s : ℕ) (fee : ℕ → ℚ) (l : Lane) (P : ℚ) :=
  (l=.none → (D.card:ℚ) ≤ P) ∧
  (l≠.none → ∃ L, i+1+L ≤ earliest s l ∧ P=fee L)

theorem reserved.idle (h : s+4 ≤ 36) (off : l ≠ .centered)
    (old : reserved D i s fee (Operation.idle.advances (decide (s=32)) l) P) :
    reserved D i (s+4) fee l P := by
  constructor
  · rintro rfl
    exact old.1 rfl
  intro nz
  have act : Operation.idle.advances (decide (s=32)) l ≠ .none := by
    cases l <;> simp [Operation.advances] at off nz ⊢
    split <;> decide
  obtain ⟨L,b,e⟩ := old.2 act
  refine ⟨L,?_,e⟩
  by_cases eq : s=32
  · subst s
    cases l <;> simp [Operation.advances,earliest] at off nz b ⊢ <;> omega
  have ne : s+4 ≠ 36 := by omega
  have before : s ≠ 36 := by omega
  cases l <;> simp [Operation.advances,earliest,eq,ne,before] at off nz b ⊢ <;> omega

theorem reserved.stop (o : Dormant w D i cut fee) (old : reserved D i 36 fee l P)
    (last : l=.none ∨ l=.b) : finish w D l P := by
  rcases last with rfl|rfl
  · exact ⟨old.1,fun _ _ ne => (ne rfl).elim⟩
  obtain ⟨L,b,rfl⟩ := old.2 (by simp)
  exact o.terminal (by simpa [earliest] using b)

theorem reserved.direct (old : reserved D i s fee ((view r vs).advances (decide (s=32)) l) P)
    (act : r≠.dark) (cold : (r.atSlot 0).central=false) :
    ∃ L, i+1+L ≤ s+r.first ∧ P=fee L := by
  have eq : (view r vs).advances (decide (s=32)) l = .a := by
    simp only [view,if_neg act,cold,Bool.false_eq_true,if_false]
    split <;> rfl
  rw [eq] at old
  obtain ⟨L,b,e⟩ := old.2 (by simp)
  exact ⟨L,le_trans (show i+1+L ≤ s from b) (Nat.le_add_right _ _),e⟩

theorem reserved.ticket (old : reserved D i s fee
    ((view .dark (visit::vs)).advances (decide (s=32)) l) P)
    (time : visit.block=s) :
    ∃ L, i+1+L ≤ visit.date+1+visit.grade ∧ P=fee L := by
  subst s
  simp only [view,if_true] at old
  split at old
  · obtain ⟨L,b,e⟩ := old.2 (by simp [Operation.advances])
    change i+1+L ≤ visit.block at b
    exact ⟨L,by unfold Visit.date;omega,e⟩
  next late =>
    obtain ⟨L,b,e⟩ := old.2 (by simp [Operation.advances])
    simp only [Operation.advances,earliest] at b
    unfold Visit.now at late
    exact ⟨L,by unfold Visit.date;split at b <;> omega,e⟩
#print axioms reserved.idle
#print axioms reserved.stop
#print axioms reserved.direct
#print axioms reserved.ticket
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
