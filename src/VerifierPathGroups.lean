import VerificationPathStages
import VerifierParent2752

/-! The two profile bits pick five contiguous groups of the 36
unpacked records. The last group has no ordinary handoff reader. -/
namespace Alias29.U2752.Verifier.PathBudget
open RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def col (k : Fin 4) : Fin 2 := ⟨k.val % 2, by omega⟩
def row (k : Fin 4) : Fin 2 := ⟨k.val / 2, by omega⟩
def shallow (k l : Fin 4) := PathSlots.shallow (col k) (row k) l
def width (k : Fin 4) (g : Fin 5) := PathSlots.count (col k) (row k) g

private theorem positive : ∀ (k : Fin 4) (g : Fin 5), 2 ≤ width k g := by decide +kernel

def start (k : Fin 4) (g : Fin 5) : Fin 36 :=
  ⟨PathSlots.first (col k) (row k) g, by
    have := PathSlots.fits_group (col k) (row k) g
    have h := positive k g
    unfold width at h
    omega⟩

def cursor (k : Fin 4) (g : Fin 5) := Combine.slot 0x5000 (start k g).val

/-- Parent.Ready.loop uses a positive count. Remove one slot for the
handoff (except on HT3), then expose the first repeating iteration. -/
def rest (k : Fin 4) (g : Fin 5) := width k g - (if g = 4 then 1 else 2)
def repeats (k : Fin 4) (g : Fin 5) := rest k g + 1

theorem room : ∀ (k : Fin 4) (g : Fin 5), (start k g).val + repeats k g ≤ 36 := by
  decide +kernel

theorem before_handoff : ∀ k g : Fin 4, (start k g.castSucc).val + repeats k g.castSucc < 36 := by
  decide +kernel

def handoff (k g : Fin 4) : Fin 36 :=
  ⟨(start k g.castSucc).val + repeats k g.castSucc, before_handoff k g⟩

theorem advance : ∀ k g : Fin 4, (handoff k g).val + 1 = (start k g.succ).val := by
  decide +kernel

theorem finish : ∀ k : Fin 4, (start k 4).val + repeats k 4 = 36 := by decide +kernel

def reads (k : Fin 4) (g : Fin 5) :=
  List.range' (start k g).val (repeats k g) ++
    if h : g.val < 4 then [(handoff k ⟨g.val,h⟩).val] else []

/-- In execution order each record occurs once, including the four
which do not generate an inline HASH. -/
theorem coverage : ∀ k : Fin 4,
    (List.finRange 5).flatMap (reads k) = List.range 36 ∧
    ((List.finRange 5).map (repeats k)).sum = 32 ∧
    ∀ g : Fin 5, (reads k g).length = width k g := by decide +kernel

def cutoff (l : Fin 4) := (control l).getD 8 0
def limit (l : Fin 4) := (control l).getD 11 0

theorem parameters : ∀ l : Fin 4,
    cutoff l = 2 * Cycles.deep l.val ∧ limit l = Cycles.h l.val ∧
    cutoff l ≤ 960 ∧ limit l ≤ 9 := by decide +kernel

/-- x28 starts at zero or one, then the separate first parent
increments it before the repeating reader. -/
theorem heights : ∀ k : Fin 4,
    repeats k 0 + 1 = 4 + (col k).val + (row k).val ∧
    ∀ l : Fin 4, shallow k l + 1 + repeats k l.succ = limit l := by decide +kernel

end Alias29.U2752.Verifier.PathBudget
