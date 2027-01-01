import Uniform2752NonceFixedLabels
import Uniform2752NonceSupplier

/-! Deduce cache activity from successful rank extraction when the ordered lists have no repeats. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open Installed.Supplier (Cache VariableSlot)
open Physical (Slot)

def Extracts (c : Cache) (p : P) (l : Width.Labels (width p) Alphabet) :=
  ∀ s : Slot, s.p = widen (packed p) → VariableSlot s →
    ∃ (o : Owner p) (r : Fin 6) (d : Fin 8)
      (index : Fin (c.labels s).length ↪ Rank p r),
      ∀ i, (c.labels s).get i = wireLabel (l o r d (index i))

theorem noRepeat {p : P} (l : Lists p) (v : Tuple p) (no : ¬ repeatsAt l v)
    (o : Owner p) (r : Fin 6) (d : Fin 8) : Function.Injective (l v o r d) := by
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (no ⟨testAt o i j h d,eq⟩)
  · exact h
  · exact False.elim (no ⟨testAt o j i h d,eq.symm⟩)

theorem fromCache {p : P} (l : Lists p) (v : Tuple p) (c : Cache)
    (yes : c.success p) (ext : Extracts c p (l v)) (off : ¬ c.active p) :
    repeatsAt l v := by
  by_contra no
  apply off
  refine ⟨yes,?_⟩
  intro s hp hv
  obtain ⟨o,r,d,index,e⟩ := ext s hp hv
  apply List.nodup_iff_injective_get.mpr
  intro i j eq
  rw [e i,e j] at eq
  exact index.injective (noRepeat l v no o r d (Fin.ext (congrArg Fin.val eq)))

#print axioms noRepeat
#print axioms fromCache
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
