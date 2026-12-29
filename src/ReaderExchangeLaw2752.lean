import ReaderDestination2752
import Uniform2752CoupledExchange

/-! ReaderTop2752 §2. Preserve the full destination law separately on
each preparation fibre. The free set and tape length may vary by fibre.
The uniform population weights the fibres by their cardinalities. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp OracleComp.EvalDist
open Alias29.U2752.Coupled (Cells Adaptive exchange exchange_injective)
open Short2755.Primary.RootGame.Counter92 (uniform)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- Only the replication index is permuted. Any observation of the
destination can include the unused words and the player's private tape. -/
theorem uniform_reindex {A B : Type} [Fintype A] [Nonempty A]
    (f : A → B) (e : A → A) (inj : Function.Injective e) :
    𝒮[(fun x => f (e x)) <$> uniform A] = 𝒮[f <$> uniform A] := by
  let _ : DecidableEq B := Classical.typeDecidableEq B
  apply evalSPMF_ext
  intro b
  simp only [probOutput_map_eq_tsum_ite, tsum_fintype, uniform,
    @probOutput_uniformSample A (SampleableType.ofFintype A)]
  refine Fintype.sum_bijective e (Finite.injective_iff_bijective.mp inj) _ _ ?_
  intro x
  rfl

variable {B Q A : Type} (N : B → Finset Q) (n : B → ℕ)

/-- All choices that determine the free set are part of the index b.
Repeated indices can encode replication weights. -/
abbrev ReaderFibres :=
  Σ b : B, (Cells (N b) → A) × (Fin (n b) → A)

local instance readerFibres_nonempty [Nonempty B] [Nonempty A] :
    Nonempty (ReaderFibres (A := A) N n) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨⟨b, fun _ => a, fun _ => a⟩⟩

variable (S : ∀ b : B, Fin (2^128) → Fin (2^128) → Adaptive (A := A) (N b) (n b))

def readerExchange (x : ReaderPopulation (ReaderFibres (A := A) N n)) :
    ReaderPopulation (ReaderFibres (A := A) N n) :=
  (⟨x.1.1, exchange (S x.1.1 x.2.1 x.2.2) x.1.2⟩, x.2)

theorem readerExchange_injective : Function.Injective (readerExchange N n S) := by
  rintro ⟨⟨b, x⟩, a, s⟩ ⟨⟨c, y⟩, d, t⟩ h
  have keys : (a, s) = (d, t) := congrArg Prod.snd h
  cases Prod.mk.inj keys with
  | intro ha hs =>
    subst d
    subst t
    have tag : b = c := congrArg (fun z => z.1.1) h
    subst c
    have eq : (Sigma.mk b (exchange (S b a s) x) : ReaderFibres (A := A) N n) =
        Sigma.mk b (exchange (S b a s) y) := congrArg Prod.fst h
    have xy : x = y := exchange_injective (S b a s) (eq_of_heq (Sigma.mk.inj eq).2)
    subst y
    rfl

/-- This transfers an initial joint draw to the exchanged destination.
The initial law still needs the correct replication multiplicities. -/
theorem readerExchange_law [Fintype B] [Fintype A] [Nonempty B] [Nonempty A]
    {D : Finset Query} (p : ProbComp (ReaderSample D))
    (dst : ReaderPopulation (ReaderFibres (A := A) N n) → ReaderSample D)
    (initial : 𝒮[p] = 𝒮[dst <$> uniform (ReaderPopulation (ReaderFibres (A := A) N n))]) :
    𝒮[p] = 𝒮[(fun x => dst (readerExchange N n S x)) <$>
      uniform (ReaderPopulation (ReaderFibres (A := A) N n))] :=
  initial.trans (uniform_reindex dst _ (readerExchange_injective N n S)).symm

#print axioms uniform_reindex
#print axioms readerExchange_injective
#print axioms readerExchange_law
end
end Uniform2752.Machine
