import Uniform2754ChainWarmProofTraceShadowLate
import Uniform2754ChainWarmProofTraceShadowOmit
import Uniform2754ChainWarmProofTraceShadowLayout
import Uniform2754ChainWarmProofTraceShadowCheckpoint
import Uniform2754ChainWarmProofTraceShadowTrace

namespace WarmCore.Intake.Shadow
set_option exponentiation.threshold 2048

/-- One packed natural for each (stage,k,i,g,F,G) page. -/
abbrev Pages := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

/-- Truncating at the proven cap makes the mass bound independent of
the certificate. All comparisons use the same decoded value. -/
def boundedWord (page index : ℕ) :=
  Nat.mod (Layout.decode (Layout.word page index)) (2^440)

theorem bounded_eq (page index : ℕ) (h : Layout.word page index >>> 20 < 420) :
    boundedWord page index = Layout.decode (Layout.word page index) := by
  unfold boundedWord
  apply Nat.mod_eq_of_lt
  change ((Layout.word page index % 1048576) <<< (Layout.word page index >>> 20)) < _
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^20 * 2^420 := Nat.mul_lt_mul_of_lt_of_le
      (Nat.mod_lt _ (by decide : 0 < 1048576)) (Nat.pow_le_pow_right (by decide) h.le)
      (Nat.two_pow_pos _)
    _ = _ := by decide +kernel

def tableWord (P : Pages) (s : ℕ) (z : Cell) (d : ℕ) :=
  if stored s z.k z.i z.g z.c z.F z.G z.C d then
    boundedWord (P s z.k z.i z.g z.F z.G) (Layout.position s (z.c+d) z.c z.C)
  else 0

def checkpointWord (Q : Pages) (s : ℕ) : Checkpoints := fun k i g F G U m =>
  Layout.decode (Layout.word (Q s k i g F G) (Checkpoint.address (U-m) m (9-k)))

theorem table_bound (P : Pages) (s : ℕ) (z : Cell) (d : ℕ) : tableWord P s z d ≤ 2^440 := by
  unfold tableWord
  split
  · exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  · exact Nat.zero_le _

theorem off_table (P : Pages) (s k i g c F G C d : ℕ) (h : ¬ stored s k i g c F G C d) :
    tableWord P s ⟨k,i,g,c,F,G,C⟩ d = 0 := if_neg h

theorem off_page (P : Pages) {s : ℕ} (hs : 2 ≤ s) (k i g F G : ℕ)
    (hp : ¬ onPage k i g G) (c C d : ℕ) :
    tableWord P s ⟨k,i,g,c,F,G,C⟩ d = 0 := by
  apply off_table
  unfold stored
  unfold onPage at hp
  omega

theorem early_support (P : Pages) {s : ℕ} (hs : s ≤ 1) (k i g F G c C d : ℕ)
    (h : c ≠ 0 ∨ C ≠ 0 ∨ d ≠ 0) :
    tableWord P s ⟨k,i,g,c,F,G,C⟩ d = 0 := by
  apply off_table
  unfold stored
  omega

theorem late_support (P : Pages) {s : ℕ} (hs : 2 ≤ s) (k i g F G : ℕ) :
    AgePoly.support (fun c C => Cell.mk k i g c F G C) (tableWord P s) (decide (s = 2)) := by
  intro c C d h
  apply off_table
  unfold stored
  simp only [decide_eq_true_eq] at h
  split at h <;> omega

#print axioms bounded_eq
#print axioms late_support
end WarmCore.Intake.Shadow
