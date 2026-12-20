import Uniform2754IncompleteWavePartition
import Uniform2754IncompleteWaveFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)
open _root_.Uniform2754.IncompleteLaw (Spec)
open Terminal

def namedRun (S : Spec) (K V : Finset (Fin n)) (x : Fin n → Choice) : ℚ≥0 :=
  ⟨runPrice S K V x,runNN ..⟩

def repairMass (v : Mon) : ℚ≥0 :=
  (v.e.factorial : ℚ≥0) * (v.j-v.e).factorial * v.w

variable {Z : Type}

theorem transitionLe (D : WordBlock) (G : Group) (T : Vec Cut ℚ≥0)
    (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r) (word : D.word = earlyTable S)
    (K V : Finset (Fin n)) (dis : Disjoint K V)
    (a k : ℕ) (hk : K.card = k) (hv : V.card = a-k)
    (good : Bool) (M i : ℕ) (hm : M < 16) (v : Mon) (x y : ℕ)
    (A : Finset Z) (r : Z → Fin n → Choice)
    (mem : ∀ z ∈ A, Terminal.legal K V false (r z) ∧ Terminal.supported (K ∪ V) (r z))
    (st : ∀ z ∈ A, maskState (K ∪ V) (r z) M ∧ (Terminal.liveSet (K ∪ V) (r z)).card = i)
    (flag : ∀ z ∈ A, good = true ↔ clearSlots V (r z) M)
    (p : Z → ℚ≥0)
    (rest : ∀ B ⊆ A, (∀ z ∈ B, ∀ w ∈ B, r z = r w) →
      ∃ E : Finset (Fin n), E.card = a-i ∧
        ∑ z ∈ B, p z ≤ repairMass v * x.factorial *
          ∑ R ∈ E.powerset, nextMass D G T i (v.l+R.card) x y * D.ret^R.card) :
    ∑ z ∈ A, namedRun S K V (r z) * p z ≤
      ((a-k).factorial * (v.e.factorial : ℚ≥0) * (v.j-v.e).factorial *
        x.factorial * y.factorial) * (D.word good M k (a-k) i * withReturns D G T a v.l i x y * v.w) := by
  let L : ℚ≥0 := repairMass v * x.factorial * (y.factorial * withReturns D G T a v.l i x y)
  have bound : ∀ B ⊆ A, (∀ z ∈ B, ∀ w ∈ B, r z = r w) → ∑ z ∈ B, (p z : ℚ) ≤ (L : ℚ) := by
    intro B sub same
    obtain ⟨E,hE,h⟩ := rest B sub same
    rw [departSum _ _ _ _ _ _ _ _ _ hE] at h
    exact_mod_cast (show ∑ z ∈ B, p z ≤ L from h)
  have b := runFamilyLe S hc hr K V dis good M i hm A r mem st flag (fun z => p z) L
    (fun z _ => (p z).property) L.property bound
  rw [hk,hv,←word] at b
  refine le_trans (b := ((a-k).factorial * D.word good M k (a-k) i) * L) ?_ ?_
  · change ((∑ z ∈ A, namedRun S K V (r z) * p z : ℚ≥0) : ℚ) ≤ _
    push_cast
    exact b
  unfold L repairMass
  exact le_of_eq (by ring)

#print axioms transitionLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
