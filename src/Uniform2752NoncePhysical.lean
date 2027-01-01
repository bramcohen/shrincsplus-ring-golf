import Uniform2752NonceRisk
import ReaderPMPhysical2752
import ReaderPMDeep2752

/-! Instantiate the nonce projection by the physical destination grid. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000
attribute [local irreducible] Bank.book

variable {D : Finset Query} {B : Type}

def deepAtPlace (p : P) (compute : B → (DeepDomain D → BitVec 256) → Zeros p)
    (b : B) (f : Tab D) := compute b (fun q => f q.val)

theorem actualCells (hb : Bank.book ⊆ D) (p : P)
    (compute : B → (DeepDomain D → BitVec 256) → Zeros p) (b : B) (f : Tab D) :
    (retain (quarter_book hb) p (deepAtPlace p compute) b f).2.1 = deepAtPlace p compute b f ∧
    tupleValue (quarter_book hb) p (deepAtPlace p compute) b f =
      f ∘ tupleCells (quarter_book hb) p (deepAtPlace p compute b f) := by
  have e : deepAtPlace p compute b (mask f) = deepAtPlace p compute b f :=
    compute_deep (compute b) f
  exact ⟨e, congrArg (fun x => f ∘ tupleCells (quarter_book hb) p x) e⟩

theorem outside (hb : Bank.book ⊆ D) (p : P) (deep : B → Tab D → Zeros p)
    {b c : B} {f g : Tab D}
    (same : retain (quarter_book hb) p deep b f = retain (quarter_book hb) p deep c g)
    (q : ↥D) (off : ¬ ∃ j, tupleCells (quarter_book hb) p (deep b (mask f)) j = q) :
    f q = g q := by
  have he : deep b (mask f) = deep c (mask g) := congrArg (fun x => x.2.1) same
  have eq : eraseTuple (quarter_book hb) p (deep b (mask f)) f q =
      eraseTuple (quarter_book hb) p (deep c (mask g)) g q :=
    congrArg (fun x => x.2.2 q) same
  rw [← he] at eq
  simpa only [eraseTuple, if_neg off] using eq

variable {Ω U S K W : Type} [Fintype Ω] [Fintype U] [Fintype S]
    [Fintype B] [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (F : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, Tab D ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)
    (idx : (Ω × U × S) ≃ B × K × W) (hb : Bank.book ⊆ D)
    (compute : ∀ p, B → (DeepDomain D → BitVec 256) → Zeros p)

def projection (p : P) :=
  retained a F ψ sd cover r idx (quarter_book hb) p (deepAtPlace p (compute p))

def tuple (p : P) :=
  values a F ψ sd cover r idx (quarter_book hb) p (deepAtPlace p (compute p))


theorem physicalIssue (issue : P → Ω × U × S → Prop)
    (bad : Ω × U × S → Prop) (I : Ω → U → S → Prop)
    (rep : ∀ p, B × Zeros p × Tab D → (Nonces p → BitVec 256) → Prop)
    (issued : ∀ z : Ω × U × S, I z.1 z.2.1 z.2.2 → ∃ p, issue p z)
    (activity : ∀ p z, issue p z → rep p ((projection a F ψ sd cover r idx hb compute) p z) ((tuple a F ψ sd cover r idx hb compute) p z))
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card (Ω × U × S) : ℚ) / 2^1500)
    (goodMap : ∀ p z, ¬ bad z →
      (∑ x, ind (rep p ((projection a F ψ sd cover r idx hb compute) p z) x)) ≤
        Fintype.card (Nonces p → BitVec 256) * (119808 * Short2755.Windows.floorQ : ℚ)) :
    (∑ o, ∑ u, ∑ s, ind (I o u s)) ≤
      ((Fintype.card Ω : ℚ) * (Fintype.card U * Fintype.card S : ℚ)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ o, ∑ u, ∑ s,
        Population.places (projection a F ψ sd cover r idx hb compute) (Population.Nonce.marked (projection a F ψ sd cover r idx hb compute) issue) o u s := by
  exact Population.Nonce.hI (projection a F ψ sd cover r idx hb compute) issue bad I (tuple a F ψ sd cover r idx hb compute) rep
    (fun p t => (univ.filter (fun z => (projection a F ψ sd cover r idx hb compute) p z = t ∧ (tuple a F ψ sd cover r idx hb compute) p z = 0)).card)
    (fun p => physical_pm a F ψ sd cover r idx (quarter_book hb) p
      (deepAtPlace p (compute p))) issued activity rare goodMap

#print axioms actualCells
#print axioms outside
#print axioms physicalIssue
end
end Uniform2752.Reader.PM
