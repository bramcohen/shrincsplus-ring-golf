import ReaderUpperNormalization2752
import Uniform2752ReaderEndpoints

/-! Move each normalized distinguished word to its canonical paid endpoint.
See ReaderUpperNormalization2752 and ReaderChainTable2752. -/
namespace Uniform2752.Reader.ConcreteKernel.UpperNormalization
open Finset ShrincsGolf
open _root_.Alias29.Contest (extend)
open _root_.Alias29.Images.Tree (htN)
open _root_.Alias29.U2752.PacketClassifier (classify_chain)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Uniform2752.Reader.PlaceLayers
  (allSched allSched_cls base chainsL cls clsK idxL offL perLeaf perTree plainL start total treesL widthL)
open _root_.Uniform2752.Reader.PM.UpperWalk (bank feedAt step)
open _root_.Uniform2752.Reuse.Mask.LogRows (endpoint leaves q_end stop)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book allSched

abbrev EndpointIndex := Σ l : Fin 4, Fin (treesL l.val) × Fin (leaves l.val) × Fin 3

def endpointClass (e : EndpointIndex) : ℕ :=
  idxL e.1.val e.2.1.val e.2.2.1.val (18 + e.1.val % 2 + e.2.2.2.val) (stop e.1.val)

private def endpointOffset (l : Fin 4) : ℕ := ![1006, 839, 1006, 838] l
private def endpointWidth (l : Fin 4) : ℕ := ![53, 42, 53, 42] l

private theorem endpointClass_formula (e : EndpointIndex) :
    endpointClass e = base e.1.val e.2.1.val + perLeaf e.1.val * e.2.2.1.val +
      endpointOffset e.1 + endpointWidth e.1 * e.2.2.2.val := by
  rcases e with ⟨l, n, i, j⟩
  fin_cases l <;> norm_num [endpointClass, idxL, offL, stop, endpointOffset, endpointWidth] <;>
    (try split_ifs) <;> omega

theorem endpointClass_lt (e : EndpointIndex) : endpointClass e < total := by
  rw [endpointClass_formula]
  rcases e with ⟨l, n, i, j⟩
  have hn := n.isLt
  have hi := i.isLt
  have hj := j.isLt
  fin_cases l <;> norm_num [base, total, start, perTree, perLeaf, offL, chainsL, plainL, htN,
    treesL, leaves, endpointOffset, endpointWidth] at hn hi hj ⊢ <;> omega

theorem endpointClass_injective : Function.Injective endpointClass := by
  intro e f same
  simp only [endpointClass_formula] at same
  rcases e with ⟨l, n, i, j⟩
  rcases f with ⟨l', n', i', j'⟩
  have hn := n.isLt
  have hn' := n'.isLt
  have hi := i.isLt
  have hi' := i'.isLt
  have hj := j.isLt
  have hj' := j'.isLt
  fin_cases l <;> fin_cases l' <;>
    norm_num [base, start, perTree, perLeaf, offL, chainsL, plainL, htN, treesL,
      leaves, endpointOffset, endpointWidth] at same hn hn' hi hi' hj hj'
  all_goals
    first
    | omega
    | have tree_eq : n = n' := Fin.ext (by omega)
      have leaf_eq : i = i' := Fin.ext (by omega)
      have column_eq : j = j' := Fin.ext (by omega)
      subst n'
      subst i'
      subst j'
      rfl

variable {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)

def endpointAt (e : EndpointIndex) : ↥D :=
  endpoint hb e.1.val e.2.1.val e.2.2.1 e.2.2.2

theorem endpointAt_class (e : EndpointIndex) :
    cls (endpointAt hb e).val = some (endpointClass e) := by
  rcases e with ⟨l, n, i, j⟩
  let c := 18 + l.val % 2 + j.val
  have hn : n.val < 2 ^ 64 := by
    have bound := n.isLt
    fin_cases l <;> norm_num [treesL] at bound ⊢ <;> omega
  have hi : i.val < 4096 := by
    have bound := i.isLt
    fin_cases l <;> norm_num [leaves] at bound <;> omega
  have leafLt : i.val < htN l.val := by
    have bound := i.isLt
    fin_cases l <;> simpa [htN, leaves] using bound
  have colLt : c < 32 := by
    have bound := j.isLt
    have parity := Nat.mod_lt l.val (by decide : 0 < 2)
    dsimp [c]
    omega
  have colIn : c < chainsL l.val := by
    have bound := j.isLt
    fin_cases l <;> norm_num [c, chainsL, plainL] <;> omega
  have stLt : stop l.val < 128 := by unfold stop; split <;> omega
  have stepIn : stop l.val + 1 < widthL l.val c := by
    fin_cases l <;> norm_num [stop, widthL, c] <;> (try split_ifs) <;> omega
  change cls (q_end l.val n.val i j) = some (idxL l.val n.val i.val c (stop l.val))
  unfold q_end cls
  rw [classify_chain _ _ _ l.isLt stLt]
  change clsK (.wotsChain l.val (n.val % 2^64) (i.val % 4096) (c % 32) (stop l.val)) =
    some (idxL l.val n.val i.val c (stop l.val))
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt colLt]
  simp [clsK, l.isLt, n.isLt, leafLt, colIn, stepIn]

private theorem distinguished_class (k : ℕ) (hk : k < total) :
    cls ((allSched 0).d0 k) = some k :=
  (congrFun (allSched_cls 0).symm _).trans ((allSched 0).hd0 k hk)

private def distinguishedAtDomain (k : ℕ) (hk : k < total) : ↥D :=
  ⟨(allSched 0).d0 k, hb (bank (step (distinguished_class k hk)))⟩

private def endpointSwapAt (k : ℕ) (listed : ∃ e : EndpointIndex, endpointClass e = k) :
    Equiv.Perm ↥D :=
  Equiv.swap
    (distinguishedAtDomain hb k (listed.choose_spec ▸ endpointClass_lt listed.choose))
    (endpointAt hb listed.choose)

def endpointSwap (q : ↥D) : ↥D :=
  match cls q.val with
  | none => q
  | some k =>
    if listed : ∃ e : EndpointIndex, endpointClass e = k then endpointSwapAt hb k listed q else q

theorem endpointSwap_unclassified (q : ↥D) (off : cls q.val = none) : endpointSwap hb q = q := by
  rw [endpointSwap, off]

private theorem endpointSwap_listed (q : ↥D) (k : ℕ) (atClass : cls q.val = some k)
    (listed : ∃ e : EndpointIndex, endpointClass e = k) :
    endpointSwap hb q = endpointSwapAt hb k listed q := by
  rw [endpointSwap, atClass, dif_pos listed]

private theorem swap_class {x z : ↥D} (same : cls x.val = cls z.val) (q : ↥D) :
    cls (Equiv.swap x z q).val = cls q.val := by
  by_cases eq : q = x
  · subst q
    rw [Equiv.swap_apply_left, same]
  by_cases eq : q = z
  · subst q
    rw [Equiv.swap_apply_right, same]
  rw [Equiv.swap_apply_of_ne_of_ne ‹q ≠ x› eq]

theorem endpointSwap_class (q : ↥D) : cls (endpointSwap hb q).val = cls q.val := by
  cases classAt : cls q.val with
  | none => simp [endpointSwap, classAt]
  | some k =>
    by_cases listed : ∃ e : EndpointIndex, endpointClass e = k
    · have left : cls (distinguishedAtDomain hb k
          (listed.choose_spec ▸ endpointClass_lt listed.choose)).val = some k := distinguished_class _ _
      have right := (endpointAt_class hb listed.choose).trans (congrArg some listed.choose_spec)
      simpa only [endpointSwap, classAt, dif_pos listed, endpointSwapAt] using
        (swap_class (left.trans right.symm) q).trans classAt
    · simp [endpointSwap, classAt, listed]

theorem endpointSwap_involutive : Function.Involutive (endpointSwap hb) := by
  intro q
  cases classAt : cls q.val with
  | none => rw [endpointSwap_unclassified hb q classAt, endpointSwap_unclassified hb q classAt]
  | some k =>
    by_cases listed : ∃ e : EndpointIndex, endpointClass e = k
    · have moved : cls (endpointSwap hb q).val = some k :=
        (endpointSwap_class hb q).trans classAt
      rw [endpointSwap_listed hb (endpointSwap hb q) k moved listed,
        endpointSwap_listed hb q k classAt listed]
      simp [endpointSwapAt]
    · have fixed : endpointSwap hb q = q := by rw [endpointSwap, classAt, dif_neg listed]
      rw [fixed, fixed]

theorem endpointSwap_at_endpoint (e : EndpointIndex) :
    endpointSwap hb (endpointAt hb e) =
      distinguishedAtDomain hb (endpointClass e) (endpointClass_lt e) := by
  have listed : ∃ f : EndpointIndex, endpointClass f = endpointClass e := ⟨e, rfl⟩
  have chosen : listed.choose = e := endpointClass_injective listed.choose_spec
  have same := congrArg (endpointAt hb) chosen
  rw [endpointSwap_listed hb _ _ (endpointAt_class hb e) listed, endpointSwapAt,
    same, Equiv.swap_apply_right]

/-- The fixed endpoint adapter simply reindexes the domain queries. -/
def endpointTableEquiv : Equiv.Perm (Tables D) where
  toFun h q := h (endpointSwap hb q)
  invFun h q := h (endpointSwap hb q)
  left_inv h := funext fun q => congrArg h (endpointSwap_involutive hb q)
  right_inv h := funext fun q => congrArg h (endpointSwap_involutive hb q)

theorem endpointTable_splice (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    endpointTableEquiv hb (spliceMsg h dummy) = spliceMsg (endpointTableEquiv hb h) dummy := by
  funext q
  by_cases held : q.val ∈ msgCoordinates
  · have fixed : endpointSwap hb q = q := by simp [endpointSwap, msg_unclassified held]
    change spliceMsg h dummy (endpointSwap hb q) = spliceMsg (endpointTableEquiv hb h) dummy q
    rw [fixed]
    simp only [spliceMsg, dif_pos held]
  · have off : (endpointSwap hb q).val ∉ msgCoordinates := by
      intro atImage
      have fixed : endpointSwap hb (endpointSwap hb q) = endpointSwap hb q := by
        simp [endpointSwap, msg_unclassified atImage]
      have eq := (endpointSwap_involutive hb q).symm.trans fixed
      apply held
      rw [eq]
      exact atImage
    change spliceMsg h dummy (endpointSwap hb q) = spliceMsg (endpointTableEquiv hb h) dummy q
    simp only [spliceMsg, dif_neg held, dif_neg off] <;> rfl

def canonicalEquiv (raw : RawTable) : Equiv.Perm (Tables D) :=
  (undoEquiv hb raw).trans (endpointTableEquiv hb)

theorem canonical_unclassified (raw : RawTable) (h : Tables D) (q : ↥D)
    (off : cls q.val = none) : canonicalEquiv hb raw h q = h q := by
  change undoTable raw h (endpointSwap hb q) = h q
  rw [endpointSwap_unclassified hb q off, undoTable_unclassified raw h q off]

theorem canonical_msgWords (raw : RawTable) (h : Tables D)
    (present : ∀ rm : Salt × Message, msg rm.1 rm.2 ∈ D) :
    msgWords present (canonicalEquiv hb raw h) = msgWords present h := by
  funext rm
  have held : msg rm.1 rm.2 ∈ msgCoordinates := mem_image.mpr ⟨rm, mem_univ _, rfl⟩
  exact canonical_unclassified hb raw h ⟨_, present rm⟩ (msg_unclassified held)

theorem canonical_at_endpoint (raw : RawTable) (h : Tables D) (e : EndpointIndex) :
    canonicalEquiv hb raw h (endpointAt hb e) = feedAt raw (extend D ∅ h) (endpointClass e) := by
  change undoTable raw h (endpointSwap hb (endpointAt hb e)) = _
  rw [endpointSwap_at_endpoint]
  exact undoTable_at_distinguished hb raw h _ (endpointClass_lt e) _

theorem canonical_splice (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    canonicalEquiv hb raw (spliceMsg h dummy) = spliceMsg (canonicalEquiv hb raw h) dummy := by
  change endpointTableEquiv hb (undoTable raw (spliceMsg h dummy)) = _
  rw [undoTable_splice hb, endpointTable_splice]

theorem canonical_inverse_splice (raw : RawTable) (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    (canonicalEquiv hb raw).symm (spliceMsg h dummy) = spliceMsg ((canonicalEquiv hb raw).symm h) dummy := by
  apply (canonicalEquiv hb raw).injective
  rw [Equiv.apply_symm_apply, canonical_splice, Equiv.apply_symm_apply]

#print axioms endpointClass_lt
#print axioms endpointClass_injective
#print axioms endpointAt_class
#print axioms endpointSwap_unclassified
#print axioms endpointSwap_class
#print axioms endpointSwap_involutive
#print axioms endpointSwap_at_endpoint
#print axioms endpointTable_splice
#print axioms canonical_unclassified
#print axioms canonical_msgWords
#print axioms canonical_at_endpoint
#print axioms canonical_splice
#print axioms canonical_inverse_splice
end
end Uniform2752.Reader.ConcreteKernel.UpperNormalization
