import Uniform2754IncompleteWaveWordDraw
import Uniform2754IncompleteTerminalOrdinarySets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteSlots (slotsOf)

theorem arrivalSlot {v : Run} {j : ℕ} (h : (v.atSlot j).arrival = true) :
    v ≠ .dark ∧ Terminal.starts v = false ∧ lagAt 0 v = j := by
  cases v <;> simp only [Run.atSlot,Terminal.starts,lagAt,slotOf] at h ⊢ <;>
    (try split_ifs at h) <;> simp_all [Event.arrival]

theorem cleanMiss {M i : ℕ} (small : M < 16) (m : i ∈ slotsOf M) (l : i < 3) :
    clean (M%8) (i+1) = false := by
  have c : ∀ M : Fin 16, ∀ i : Fin 3, i.val ∈ slotsOf M.val →
      clean (M.val%8) (i.val+1) = false := by decide +kernel
  exact c ⟨M,small⟩ ⟨i,l⟩ m

theorem silentOfClear {k : Fin 3} {B M : ℕ} {r : Ticket} {b : Bucket n} {x : Fin n → Choice}
    (runs : modelsAt k r b univ B x) (small : M < 16)
    (clear : clearSlots (Terminal.added univ x false) x M)
    (i : ℕ) (m : i ∈ slotsOf M) (l : i < 3) (a : Fin n) :
    (Reentry.event (Event.path k (b a)) (Event.path k r) (B+i+1)).arrival = false := by
  rw [Nat.add_assoc]
  change (slot _ _ B (i+1)).arrival = false
  rw [(runs a (mem_univ a)).2 _ (by omega)]
  by_contra! bad
  obtain ⟨act,st,lag⟩ := arrivalSlot (Bool.eq_true_of_not_eq_false bad)
  have yes : a ∈ Terminal.added univ x false := by
    simp [Terminal.added,Terminal.active,Terminal.prior,act,st]
  have eq := clear a yes
  rw [lag,cleanMiss small m l] at eq
  contradiction

#print axioms silentOfClear
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
