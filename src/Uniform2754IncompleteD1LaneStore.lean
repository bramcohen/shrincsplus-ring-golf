import Uniform2754IncompleteD1EighthPack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

structure LaneCell where
  state : State
  word : ℕ
  mass : ℕ

structure LaneStore where
  size : ℕ
  index : ℕ → ℕ
  cell : ℕ → LaneCell

def laneKey (s : State) :=
  let masks := fun (l : List ℕ) => l.foldl (fun n h => 8*n+h) 0
  ((s.center*16+s.flags)*2+s.pending.toNat)*2^24 +
    masks s.marks.active * 2^12 + masks s.marks.retired

def LaneStore.valid (d : LaneStore) (w : ℕ) (f : ℕ → State → ℕ) :=
  ∀ i < d.size, (d.cell i).word = f w (d.cell i).state ∧
    (d.cell i).mass = f 0 (d.cell i).state

/-- The index is only a hint. Comparing the full state allows arbitrary keys and collisions. -/
def LaneStore.lookup (d : LaneStore) (w : ℕ) (f : ℕ → State → ℕ) (b : ℕ) (s : State) :=
  let i := d.index (laneKey s)
  let row := d.cell i
  if i < d.size ∧ row.state = s then
    if b = w then row.word else if b = 0 then row.mass else f b s
  else f b s

theorem LaneStore.lookupEq {d : LaneStore} {w : ℕ} {f : ℕ → State → ℕ}
    (ok : d.valid w f) : d.lookup w f = f := by
  funext b s
  simp only [lookup]
  split
  · rename_i hit
    obtain ⟨word,mass⟩ := ok _ hit.1
    rw [word,mass,hit.2]
    split
    · subst b
      rfl
    split
    · subst b
      rfl
    rfl
  rfl

def LaneStore.test (d : LaneStore) (w : ℕ) (f : ℕ → State → ℕ) (i : ℕ) :=
  let row := d.cell i
  row.word == f w row.state && row.mass == f 0 row.state

theorem LaneStore.ofTest {d : LaneStore} {w : ℕ} {f : ℕ → State → ℕ}
    (ok : ∀ i < d.size, d.test w f i = true) : d.valid w f := by
  simpa only [valid,test,Bool.and_eq_true,beq_iff_eq] using ok

#print axioms LaneStore.lookupEq
#print axioms LaneStore.ofTest
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
