import ReaderLinkGridLaw2752

/-! ReaderLinkMarginal2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752.PacketClassifier (classifyQuery)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (Tab treeKind class_cell upperTag)

structure Profile (B E : Type) (D : Finset Query) (N : ℕ) where
  record : B → Tab D → E
  cells : E → Finset Query
  inside : ∀ e, cells e ⊆ D
  tree : ∀ e, ∀ q ∈ cells e, treeKind (classifyQuery q)
  trace : ∀ e, TableTrace (cells e) N
  records : E → Records
  stable : ∀ e b f g, record b f = e →
    (∀ q, (¬ ∃ j, treeCells (inside e) j = q) → g q = f q) → record b g = e

namespace Profile
variable {Z B K W E : Type} {D : Finset Query}
    [Fintype Z] [Fintype B] [Fintype K] [Fintype W] [Fintype E]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (perm : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, Tab D ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)
    (index : Z ≃ B × K × W)
    (H : Profile B E D N)

def cost (e : E) (x : CellTable (H.cells e)) := ind ((H.trace e).bad (H.records e) x)

def atRecord (e : E) (t : Tab D) := H.cost e (t ∘ treeCells (H.inside e))

def event (b : B) (t : Tab D) := H.atRecord (H.record b t) t

theorem bound (cap : N ≤ 2^127) :
    (∑ z, H.event (index z).1 (destination a perm ψ sd cover r index z)) ≤
      (Fintype.card Z : ℚ) * (6 * (N : ℚ) * floorQ^2) := by
  let t := destination a perm ψ sd cover r index
  let π := fun z => H.record (index z).1 (t z)
  let rate := 6 * (N : ℚ) * floorQ^2
  have per (e : E) :
      (∑ z ∈ univ.filter (fun z => π z = e), H.event (index z).1 (t z)) ≤
        ∑ _z ∈ univ.filter (fun z => π z = e), rate := by
    let v := fun z => t z ∘ treeCells (H.inside e)
    have eq := tree_pm (H.inside e) (H.tree e) a perm ψ sd cover r
      (fun b f => H.record b f = e) (H.stable e) index (fun z => π z = e) v
      (fun _ => Iff.rfl) (fun _ _ => rfl)
    calc
      _ = ∑ z ∈ univ.filter (fun z => π z = e), H.cost e (v z) := by
        refine sum_congr rfl fun z hz => ?_
        change H.atRecord (π z) (t z) = _
        rw [show π z = e from (mem_filter.mp hz).2]
        rfl
      _ ≤ ∑ z ∈ univ.filter (fun z => π z = e), (fun _ : CellTable (H.cells e) => rate) (v z) := by
        rw [eq (H.cost e), eq (fun _ => rate)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact (H.trace e).table_bound (H.records e) cap
  calc
    _ ≤ ∑ _z : Z, rate := by
      rw [← Finset.sum_fiberwise (s := univ) (g := π)
        (f := fun z => H.event (index z).1 (destination a perm ψ sd cover r index z)),
        ← Finset.sum_fiberwise (s := univ) (g := π) (f := fun _ => rate)]
      exact sum_le_sum fun e _ => per e
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

#print axioms bound
end Profile
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
