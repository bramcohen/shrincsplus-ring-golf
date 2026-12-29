import Uniform2752InteriorBandAssembly
import Uniform2752InteriorBandTraces

/-! Specialize the path program to the selected schedule and
the exact band numerator signature. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
namespace InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {I X J : Type} [Fintype X] [Fintype J]
    {k : Fin 3} {q : ℕ} {c : Case} {f : Kernel}

structure BandProof (X J : Type) [Fintype X] [Fintype J]
    (p : PathsAt I k q) (c : Case) (price : I → ℚ) (f : Kernel) where
  inputs : Inputs
  prog : Program X
  v : ℕ → X → ℚ
  e : ℕ → X → ℚ
  trace : I → Program.Trace X inputs.blocks.length
  checks : prog.Checked inputs J v e
  recur : RecurTarget inputs.den inputs.front inputs.T0 inputs.T4 inputs.blocks inputs.initial
  eval : inputs.roundedValue = some (f k q c (previous k q c))
  pay : ∀ u, ∑ i ∈ p.members selected c with trace i = u,
    price i * ((16 * 2^k.val : ℚ)^q * 2^200) ≤ prog.charge u

theorem BandProof.bound {p : PathsAt I k q} {price : I → ℚ}
    (h : BandProof X J p c price f) :
    ∑ i ∈ p.members selected c, price i ≤ kernelCost f k q c :=
  h.checks.price_bound h.recur h.eval _ h.trace price _ (by positivity) h.pay

theorem sound_of_programs {A : Fin 3 → ℕ → Type}
    (p : ∀ k q, PathsAt (A k q) k q) (f : Kernel)
    (price : ∀ k q, Case → A k q → ℚ)
    (cost : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      ∀ x ∈ (p k q).members selected c, avg (fun a => avg ((p k q).mass x a)) ≤ price k q c x)
    (proofs : ∀ k q, 4 ≤ q → q ≤ 28 → ∀ c ∈ cases selected k q,
      ∃ (X J : Type) (_ : Fintype X) (_ : Fintype J),
        Nonempty (BandProof X J (p k q) c (price k q c) f)) :
    Sound f (fun k q => (p k q).sched selected) := by
  apply sound_of_paths p f price cost
  intro k q lo hi c hc
  obtain ⟨X,J,fx,fj,⟨h⟩⟩ := proofs k q lo hi c hc
  exact h.bound

#print axioms sound_of_programs
end
end InteriorFold.Bands
end Short2755.Primary.RootGame.Alias29.Reentry
