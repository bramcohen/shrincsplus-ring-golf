import Uniform2754HighSourceOrderedEventOrdEarlyLabels
import Uniform2754HighSourceOrderedEventOrdEarlyWires
import Uniform2754HighSourceOrderedEventOrdEarlyOrder

/-! Translate numerical labels into witness coordinates. Only the
coverage of flags, retained node addresses and daily boundaries
remains after checking the binary and ternary schedule. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {R : ℕ → Slice} (B : Blocks R) (path : ℕ → Site)

def decode : _root_.Uniform2754.EarlyReplay.Label → Option B.Wire
  | .flag t z => some (.flag (t,Arm.point path t (z : Position)))
  | .node i p => some (.node i p)
  | .carry xs => some (.carry xs)
  | .state t j =>
    if ht : t < 47 then
      if hd : (⟨t,ht⟩ : Fin 47) ∈ days then
        let i : ↥days := ⟨⟨t,ht⟩,hd⟩
        if hj : j < B.n i then some (.state i ⟨j,hj⟩) else none
      else none
    else none

def decodeAll (xs : List _root_.Uniform2754.EarlyReplay.Label) (i : ℕ) := xs[i]?.bind (B.decode path)

theorem decode_state (i : ↥days) (j : Fin (B.n i)) :
    B.decode path (.state i.val.val j.val) = some (.state i j) := by
  rcases i with ⟨⟨t,ht⟩,hd⟩
  rcases j with ⟨j,hj⟩
  simp [decode,ht,hd,hj]

theorem decode_flag (t : ℕ) (x : Site) :
    B.decode path (.flag t (pos path t x).val) = some (.flag (t,x)) := by
  rw [decode,ZMod.natCast_zmod_val]
  have h : Arm.point path t (pos path t x) = x := (Arm.point path t).apply_symm_apply x
  rw [h]

theorem decode_mem {xs : List _root_.Uniform2754.EarlyReplay.Label} {z : _root_.Uniform2754.EarlyReplay.Label} (hz : z ∈ xs) :
    ∃ i, B.decodeAll path xs i = B.decode path z := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
  exact ⟨i,by rw [decodeAll,hi]; rfl⟩

theorem from_labels {xs : List _root_.Uniform2754.EarlyReplay.Label} {a : Expr} {l : List Arm} {W : Finset Pin}
    (ha : _root_.Uniform2754.EarlyReplay.Label.agrees xs a)
    (hf : ∀ p ∈ W, _root_.Uniform2754.EarlyReplay.Label.flag p.1 (pos path p.1 p.2).val ∈ xs)
    (hn : ∀ i p, Arm.kept R W l i p → _root_.Uniform2754.EarlyReplay.Label.node i p ∈ xs)
    (hs : ∀ i : ↥days, ∀ j : Fin (B.n i), _root_.Uniform2754.EarlyReplay.Label.state i.val.val j.val ∈ xs) :
    B.Names l W a (B.decodeAll path xs) := by
  constructor
  · intro i hi
    unfold decodeAll
    cases h : xs[i]? with
    | none => rfl
    | some z => exact False.elim (hi z.ternary ((_root_.Uniform2754.EarlyReplay.Label.post_iff ha i _).mpr ⟨z,h,rfl⟩))
  · intro i hi
    obtain ⟨z,hz,ht⟩ := (_root_.Uniform2754.EarlyReplay.Label.post_iff ha i _).mp hi
    rw [decodeAll,hz]
    cases z <;> simp [_root_.Uniform2754.EarlyReplay.Label.ternary,decode,binary] at ht ⊢
  · rintro ⟨t,x⟩ hp
    obtain ⟨i,hi⟩ := B.decode_mem path (hf (t,x) hp)
    exact ⟨i,hi.trans (B.decode_flag path t x)⟩
  · exact fun i p h => B.decode_mem path (hn i p h)
  · intro i j
    obtain ⟨k,hk⟩ := B.decode_mem path (hs i j)
    exact ⟨k,hk.trans (B.decode_state path i j)⟩

#print axioms from_labels
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
