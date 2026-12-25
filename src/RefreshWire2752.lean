import Refresh2752
import Uniform2752LoopTape

/-! Section 3.2. The finite refresh law for the 2^25 salt tape, and the
part of the actual query table visible to one visit. A prefix oracle can
answer the current and earlier queries, including wraparound of the salt.
Unseen message queries have a fixed dummy answer in that oracle. -/

namespace Uniform2752.Refresh
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream pool

abbrev Env (D : Finset Query) (N : ℕ) := Sample D (BitVec 256) N
abbrev Fresh (D : Finset Query) := Draw D (BitVec 256)

variable {D : Finset Query} {s : MachineState} {N n : ℕ}

/-- The original one-table average, with the *actual* seed-selected
stream, equals the refreshed average. The integrand sees the hidden
outside hash and the tape, and may use them jointly. -/
theorem tapeRefresh (sub : pool s ⊆ D) (keep : BitVec 256 → Set D) (n : ℕ)
    (f : Hash → (Fin (2^25) → BitVec 256) → ℝ) :
    (𝔼 g : D → BitVec 256, let h := extend D ∅ g
      f (hide s h) (fun i => h (index s h i.val))) =
    𝔼 x : Env D (2^25), 𝔼 o, let y := refresh keep n x o
      f (hide s (extend D ∅ y.1)) y.2 := by
  let G (x : Env D (2^25)) := f (hide s (extend D ∅ x.1)) x.2
  refine (tape_expect sub (by decide +kernel) f).trans (Eq.trans ?_ (refreshMean keep n G).symm)
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The outside entries and the tape through the current visit suffice.
The remaining message answers may be arbitrary. -/
structure Visible (s : MachineState) (n : ℕ) (x : Env D N) (h : Hash) : Prop where
  outside : ∀ q, q ∉ Set.range (message s) → h q = extend D ∅ x.1 q
  salt : ∀ i : Fin N, i.val < N - n → h (index s (extend D ∅ x.1) i.val) = x.2 i

theorem seed_out (s : MachineState) : seed s ∉ Set.range (message s) :=
  fun ⟨r, e⟩ => seed_ne s r e

/-- A concrete oracle for pricing this one attempt. -/
def prefixHash (s : MachineState) (n : ℕ) (x : Env D N) : Hash := fun q =>
  if hi : ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val then
    x.2 hi.choose
  else hide s (extend D ∅ x.1) q

private theorem msg_at (len : N ≤ 2^64) (s : MachineState) (h : Hash) (i : Fin N) :
    index s h i.val ∈ Set.range (message s) := by
  rw [index, stream_index len]
  exact Set.mem_range_self _

theorem prefix_visible (len : N ≤ 2^64) (s : MachineState) (n : ℕ) (x : Env D N) :
    Visible s n x (prefixHash s n x) := by
  constructor
  · intro q hq
    unfold prefixHash
    split
    · rename_i mem
      obtain ⟨i,_,rfl⟩ := mem
      exact (hq (msg_at len s _ i)).elim
    exact if_neg hq
  · intro i hi
    unfold prefixHash
    split
    · rename_i mem
      exact congrArg x.2 (stream_injective len s (extend D ∅ x.1 (seed s))
        (by simpa only [index] using mem.choose_spec.2.symm))
    · rename_i neg
      exact (neg ⟨i,hi,rfl⟩).elim

variable {x y : Env D N} {locked : Set D}

/-- An outside coordinate is required only when the table contains it.
The default is the same for every table. -/
def Kept (locked : Set D) (q : Query) := ∀ hq : q ∈ D, (⟨q,hq⟩ : D) ∈ locked

theorem Free.extend_eq (same : Free locked n x y) {q : Query} (ok : Kept locked q) :
    extend D ∅ y.1 q = extend D ∅ x.1 q := by
  by_cases h : q ∈ D
  · simp only [extend, dif_pos h, same.outside (ok h)]
  · simp only [extend, dif_neg h]

theorem Free.previous (same : Free locked n x y) {before : Set D} (sub : before ⊆ locked) :
    Free before (n+1) x y :=
  ⟨same.outside.mono sub, fun i hi => same.earlier i (by omega)⟩

/-- Two samplers with the same fresh input can differ only on optional
coordinates that the selective sampler leaves alone. -/
theorem refresh_agree [NeZero N] {keep : BitVec 256 → Set D}
    (safe : ∀ a, locked ⊆ keep a) (n : ℕ) (x : Env D N) (o : Fresh D) :
    Free (locked ∪ (keep o.1)ᶜ) n (refresh (fun _ => locked) n x o) (refresh keep n x o) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro q hq
  change paint (keep o.1) x.1 o.2 q = paint locked x.1 o.2 q
  rcases hq with h | h
  · exact (paintFree _ _ _ (safe _ h)).trans (paintFree _ _ _ h).symm
  · exact (paintNew _ _ _ h).trans (paintNew _ _ _ (fun hq => h (safe _ hq))).symm

#print axioms tapeRefresh
#print axioms prefix_visible
#print axioms refresh_agree
end
end Uniform2752.Refresh
