import Uniform2752InteriorHistoryTrace
import Uniform2752InteriorBandPhysicalProgram

/-! Initial and terminal obligations for the layer-free trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Bands.Boundary Uniform2752InteriorBandTargets

def start (n : Fin 29) : State := (0,0,n,false)

def initial (u q : ℕ) (s : State) : ℚ :=
  if s = start s.2.2.1 then (binomial u q s.2.2.1.val : ℚ) else 0

def terminal (G : ℕ → ℕ → ℚ) (s : State) : ℚ :=
  if goodEnd s then G s.2.1.val s.2.2.1.val * 2^200 else 0

def program (u q : ℕ) (G : ℕ → ℕ → ℚ) (w : ℕ → State → State → ℚ) : Program State :=
  ⟨w, mark, terminal G, initial u q, fun s => s.2.2.1.val⟩

theorem initial_mass (u q c : ℕ) (hc : c ≤ 28) :
    (∑ s : State with s.2.2.1.val = c, initial u q s) = (binomial u q c : ℚ) := by
  let n : Fin 29 := ⟨c, by omega⟩
  rw [sum_eq_single_of_mem (start n) (mem_filter.mpr ⟨mem_univ _, rfl⟩)]
  · simp [initial,start,n]
  · intro s hs ne
    have eq : s.2.2.1 = n := Fin.ext (mem_filter.mp hs).2
    unfold initial
    rw [if_neg (fun e => ne (e.trans (congrArg start eq)))]

theorem terminal_bound (G : ℕ → ℕ → ℚ) (pos : 0 ≤ G 0 0) (s : State) :
    (addr 11 s).change = 0 ∧ ((addr 11 s).flag = 0 ∨ (addr 11 s).flag = 4) ∧
      (addr 11 s).count ≤ 12 ∧ terminal G s ≤ G (addr 11 s).flag (addr 11 s).count * 2^200 := by
  by_cases h : goodEnd s
  · simp only [addr,h,not_true_eq_false,and_false,if_false,terminal,if_true]
    exact ⟨h.1,h.2.1,h.2.2.1,le_rfl⟩
  · unfold addr terminal
    rw [if_pos (And.intro rfl h), if_neg h]
    exact ⟨rfl,Or.inl rfl,by decide,mul_nonneg pos (by positivity)⟩

theorem program_checked {u q : ℕ} {G : ℕ → ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {p : Inputs} {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ}
    (h : Ends u q p G) (hq : q ≤ 28) (pos : 0 ≤ G 0 0)
    (fit : EntryFit p.den p.blocks phys) (mix : MixFit p.front p.blocks H)
    (w0 : ∀ b s x, b < 11 → 0 ≤ w b s x)
    (dates : ∀ b, b < 11 → ∀ s, PhysicalDate phys H p (program u q G w) addr b s) :
    (program u q G w).Checked p State (continuation p addr false) (continuation p addr true) := by
  refine physical_program h hq fit mix _ addr w0 ?_ dates (terminal_bound G pos) ?_
    (initial_mass u q) ?_
  · intro s
    change 0 ≤ initial u q s
    unfold initial
    split <;> positivity
  · intro s nz
    change initial u q s ≠ 0 at nz
    change s.2.2.1.val ≤ q
    by_contra! gt
    simp [initial,binomial,Nat.choose_eq_zero_of_lt gt] at nz
  · intro s nz
    change initial u q s ≠ 0 at nz
    have eq : s = start s.2.2.1 := by
      by_contra bad
      simp [initial,bad] at nz
    generalize s.2.2.1 = i at eq
    subst s
    simp [addr,program,start]

#print axioms initial_mass
#print axioms terminal_bound
#print axioms program_checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
