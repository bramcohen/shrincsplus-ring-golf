import Uniform2754HighSourceReads
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (t : Fin n → ℕ)

theorem readShallow (j : ℕ) (hj : j<44) (low : ∀ a, j+1≤t a) :
    reads t (shallowRule k n x j) := by
  unfold shallowRule
  apply reads.either
  · apply reads.either
    · apply readsRequest
      intro a u d m y b
      simp only [Wide.start k y u b ((low a).trans d) (by omega)]
    apply readsRequest
    intro a u d m y b
    have h := low a
    have e : Sibling (Event.path k (Wide.replace y u b)) j=Sibling (Event.path k y) j := by
      unfold Sibling
      rw [Wide.start k y u b (by omega : j≤u) (by omega)]
      change step _ (!Event.turn _ _) = _
      rw [Wide.before y u b (by omega : j<u) (by omega)]
      rfl
    simp only [e]
    unfold Event.digits
    rw [Wide.ranks]
  unfold Rule.bits
  apply reads.cast
  apply reads.both <;> apply readsRequest <;> intro a u d m y b <;>
    simp only [Wide.start k y u b ((low a).trans d) (by omega)]

theorem readFirst (i : ℕ) (hi : i<44) (low : ∀ a, i+1≤t a) :
    reads t (firstRule k n x i hi) := by
  unfold firstRule
  apply reads.cast
  apply reads.both
  · apply readsEvery
    intro j u
    have d := List.mem_range.mp u
    exact readShallow k x t j (by omega) (fun a => (Nat.succ_le_succ d.le).trans (low a))
  exact (readShallow k x t i hi low).flip

theorem readFront (i : ℕ) (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (low : ∀ a, i+1≤t a)
    (markers : ∀ j, i+1+(g.get j).1 ≤ t (f j))
    (last : ∀ j, i+1+(g.get j).1 ≤ 46) :
    reads t (frontRule k x i g hi f) := by
  apply reads.both (readFirst k x t i hi low)
  apply readsEvery
  intro j _
  apply readsAt
  intro u d m y b
  unfold occupied
  rw [Wide.start k y u b ((markers j).trans d) (last j)]

theorem frontFree (i : ℕ) (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (low : ∀ a, i+1≤t a)
    (markers : ∀ j, i+1+(g.get j).1 ≤ t (f j))
    (last : ∀ j, i+1+(g.get j).1 ≤ 46)
    (H : Box n) (e : H ∈ (frontRule k x i g hi f).yes) (a : Fin n) :
    Exposed k (t a) (H a) :=
  fun u d m y b => ((readFront k x t i hi g f low markers last).1 H e a u d m y b).mp
#print axioms frontFree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
