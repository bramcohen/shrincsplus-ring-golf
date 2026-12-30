import HeavyWordEntry2752
import HeavyStagePeak2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

-- Arrival units and grouping follow FirstCover.Tariff at af03faba05.
structure Data where
  arrival : Fin 4 → ℕ → ℕ
  miss : ℕ → ℕ
  front : Fin 7 → ℕ
  guard : Bool → Fin 34 → ℚ
  guard_nn : ∀ f c, 0 ≤ guard f c
  enhanced : Bool

def time (z : Fin 11) (a : Fin 4) := 4*z.val+a.val

def support (k : Fin 3) (z : Fin 11) : Words.Mask :=
  univ.filter fun a => 11 ≤ 4+k.val+time z a

theorem support_iff (k : Fin 3) (z : Fin 11) (a : Fin 4) :
    a ∈ support k z ↔ 1024 < 2^(4+k.val) * 2^(time z a) := by
  rw [support,mem_filter,← pow_add]
  change (_ ∧ _) ↔ (2:ℕ)^10 < _
  rw [pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

def group (f : Fin 8) : Fin 4 := ⟨f.val/2,by omega⟩

def cap (v : Data) (z : Fin 11) (f : Fin 8) :=
  (univ.sup (fun a : Fin 4 => v.arrival (group f) (time z a)) + 31) / 32

theorem cap_bound (v : Data) (z : Fin 11) (f : Fin 8) (a : Fin 4) :
    v.arrival (group f) (time z a) ≤ 32 * cap v z f := by
  have h := le_sup (s := univ) (f := fun i : Fin 4 => v.arrival (group f) (time z i)) (mem_univ a)
  unfold cap
  omega

def inputs (v : Data) (k : Fin 3) (z : Fin 11) : Words.Inputs :=
  ⟨support k z,cap v z,v.enhanced⟩

def accepts (j : ℕ) (z : Fin 11) (l : Entry) (M : Words.Mask) :=
  (∀ a, time z a = j → a ∈ M) ∧
    l.toState.2.val = (2*l.fromState.2.val +
      (decide (∃ a ∈ M, j < time z a ∧ time z a ≤ 35)).toNat) % 8

def toll (v : Data) (j : ℕ) (z : Fin 11) (l : Entry) (free : Option (Fin 4)) (M : Words.Mask) : ℚ :=
  if accepts j z l M then ∏ a ∈ free.elim M M.erase,
    if time z a = j then 1 else (v.miss (time z a) : ℚ) / 2^88
  else 0

theorem toll_nn (v : Data) (j : ℕ) (z : Fin 11) (l : Entry) (free : Option (Fin 4)) (M : Words.Mask) :
    0 ≤ toll v j z l free M := by
  unfold toll
  split
  · apply prod_nonneg
    intro a _
    split <;> positivity
  exact le_rfl

#print axioms support_iff
#print axioms cap_bound
#print axioms toll_nn
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
