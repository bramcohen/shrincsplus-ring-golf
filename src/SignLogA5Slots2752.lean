import SignLogOwnerStored2752
import SignPathStages

/-! Bounded path prefixes on the four physical strips. See SignLogA5Slots2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (low high value)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def StoredPrefix (k : Fin 4) (n : ℕ) (s : MachineState) : Prop :=
  ∀ j, j < n → ∃ x : Fin (2^104 * Verifier.pathRadix (Wire.pathMod k (slot j))),
    words s (addr (slot j)) = (low x.val,high x.val)

def TopSiblings (p : Place) (s : MachineState) : Prop :=
  ∀ j, j < topCount (profile p) →
    value (topNode p s j).1 (topNode p s j).2 < 131 * 2^120

def LowerSiblings (p : Place) (l : Lower.Layer) (ps : Lower.Pairs) (s : MachineState) : Prop :=
  ∀ j, j < count (profile p) l →
    value (lowerNode p l ps s j).1 (lowerNode p l ps s j).2 < 131 * 2^120

variable {s t : MachineState} {n : ℕ} {k : Fin 4} {p : Place} {l : Lower.Layer}

theorem StoredPrefix.move (f : StoredPrefix k n s) (fr : Span s t) : StoredPrefix k n t := by
  intro j hj
  obtain ⟨x,hx⟩ := f j hj
  exact ⟨x,(fr.keeps n j hj).trans hx⟩

theorem topPrefix (table : PathData.Table s) (out : HT3.Output p.2.2.2.val s t)
    (ok : TopSiblings p s) : StoredPrefix (profile p) (topCount (profile p)) t := by
  intro j hj
  exact ⟨Wire.pathField (profile p) (slot j) _ (ok j hj),
    (top_strip (p := p) table out hj).trans (encoded_field _ _ _ _ (ok j hj))⟩

theorem Stage.store (a : Stage p l s t)
    (old : StoredPrefix (profile p) (start (profile p) l) s)
    (ok : LowerSiblings p l a.pairs a.first) :
    StoredPrefix (profile p) (start (profile p) l + count (profile p) l) t := by
  refine StoredPrefix.move ?_ a.reveal
  intro j hj
  by_cases early : j < start (profile p) l
  · obtain ⟨x,hx⟩ := old.move a.body j early
    have lim := room (profile p) l
    exact ⟨x,(lower_keeps a.path (by omega) j early).trans hx⟩
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    have hq : q < count (profile p) l := by omega
    exact ⟨Wire.pathField (profile p) (slot (start (profile p) l + q)) _ (ok q hq),
      (lower_strip (p := p) a.table a.path hq).trans (encoded_field _ _ _ _ (ok q hq))⟩

#print axioms StoredPrefix.move
#print axioms topPrefix
#print axioms Stage.store
end Alias29.U2752.Signer.Scan.PathWire
