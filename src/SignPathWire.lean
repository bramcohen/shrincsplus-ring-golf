import SignPathEncoding
import SignPathStrip

/-! Collecting the 36 path fields at the owner return. The gaps are
the intervening caller code, outside the five path routines. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value low high)
open Lower (Layer Pairs)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure Walk (p : Place) (t : MachineState) where
  topIn : MachineState
  topOut : MachineState
  lowerIn : Layer → MachineState
  lowerOut : Layer → MachineState
  pairs : Layer → Pairs
  ownerIn : MachineState
  ownerPairs : Pairs
  index : Nat
  topTable : PathData.Table topIn
  lowerTable : ∀ l, PathData.Table (lowerIn l)
  topRun : HT3.Output p.2.2.2.val topIn topOut
  lowerRun : ∀ l, Lower.Output l (row p l) (start (profile p) l) (pairs l) (lowerIn l) (lowerOut l)
  ownerRun : OwnerPath.Output (owner (profile p)) index (ownerStart (profile p)) ownerPairs ownerIn t
  gap3 : Keeps (topCount (profile p)) topOut (lowerIn .ht2)
  gap2 : Keeps (start (profile p) .ht1) (lowerOut .ht2) (lowerIn .ht1)
  gap1 : Keeps (start (profile p) .ht0) (lowerOut .ht1) (lowerIn .ht0)
  gap0 : Keeps (ownerStart (profile p)) (lowerOut .ht0) ownerIn

namespace Walk
variable {p : Place} {t : MachineState} (w : Walk p t)

/-- A node is the actual sibling pair in the corresponding routine's input. -/
def Source (i : Fin 36) (x : Word × Word) : Prop :=
  (∃ q, q < topCount (profile p) ∧ slot q = i ∧ x = topNode p w.topIn q) ∨
  (∃ l q, q < count (profile p) l ∧ slot (start (profile p) l + q) = i ∧
    x = lowerNode p l (w.pairs l) (w.lowerIn l) q) ∨
  (∃ q, q ≤ OwnerPath.top (owner (profile p)) ∧ slot (ownerStart (profile p) + q) = i ∧
    x = ownerNode (profile p) w.index w.ownerPairs w.ownerIn q)

theorem retained : Keeps (topCount (profile p)) w.topOut t ∧
    ∀ l, Keeps (start (profile p) l + count (profile p) l) (w.lowerOut l) t := by
  have step (l : Layer) (h : Keeps (start (profile p) l + count (profile p) l) (w.lowerOut l) t) :
      Keeps (start (profile p) l) (w.lowerIn l) t :=
    (lower_keeps (w.lowerRun l) (le_trans (Nat.le_add_right _ _) (room _ _))).trans
      h (Nat.le_add_right _ _)
  have h0 := w.gap0.trans (owner_keeps w.ownerRun) (le_refl _)
  have h1 := w.gap1.trans (step .ht0 h0) (le_refl _)
  have h2 := w.gap2.trans (step .ht1 h1) (le_refl _)
  refine ⟨w.gap3.trans (step .ht2 h2) (le_refl _), ?_⟩
  intro l
  cases l
  · exact h2
  · exact h1
  · exact h0

theorem at_slot (i : Fin 36) :
    ∃ x, w.Source i x ∧ words t (addr i) = enc (profile p) i x := by
  obtain ⟨front,mid⟩ := w.retained
  rcases cover (profile p) i with ⟨q,hq,rfl⟩ | ⟨l,q,hq,rfl⟩ | ⟨q,hq,rfl⟩
  · exact ⟨_,.inl ⟨q,hq,rfl,rfl⟩,(front q hq).trans (top_strip w.topTable w.topRun hq)⟩
  · exact ⟨_,.inr (.inl ⟨l,q,hq,rfl,rfl⟩),(mid l (start (profile p) l + q) (by omega)).trans
      (lower_strip (w.lowerTable l) (w.lowerRun l) hq)⟩
  · exact ⟨_,.inr (.inr ⟨q,hq,rfl,rfl⟩),owner_strip w.ownerRun hq⟩

def Bounded := ∀ i x, w.Source i x → value x.1 x.2 < 131 * 2^120

/-- The path function has exactly the dependent type of the path
component of the signature. Each value comes from its input sibling. -/
theorem fields (bound : w.Bounded) :
    ∃ path : (i : Fin 36) → Fin (2^104 * Verifier.pathRadix (Wire.pathMod (profile p) i)),
      ∀ i, words t (addr i) = (low (path i).val, high (path i).val) ∧
        ∃ x, ∃ h : w.Source i x,
          path i = Wire.pathField (profile p) i (value x.1 x.2) (bound i x h) := by
  choose x h eq using w.at_slot
  refine ⟨fun i => Wire.pathField (profile p) i (value (x i).1 (x i).2) (bound i _ (h i)), ?_⟩
  intro i
  exact ⟨(eq i).trans (encoded_field (profile p) i _ _ (bound i _ (h i))),x i,h i,rfl⟩

end Walk
end Alias29.U2752.Signer.Scan.PathWire
