import SignHT3OpenValues
import SignPathEncoding
import SignPathStrip
import SignOfferUpper

/-! Execute the zero-HASH HT3 opening. The first sibling supplies the
HT2 offer target and field 143. The remaining siblings go to the path
strip, and the opposite top quotient goes to field 139. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.Images.FieldTree.Sr (VT)
open Uniform2752.Visit.HT3 (OpenScan Opened open3 route tipOf bitsBelow route_top)
open Uniform2752.Digest (Place)
open Alias29.U2752.Top (Top2752)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathWire (profile topCount slot addr words)

variable {S : OpenScan} {t : Top2752 S.toScan} {p : Place} {o : Opened} {s u : MachineState}

/-- Each lower coordinate is too small to contribute to the tree
argument at bit 28, including both short-path profiles. -/
theorem tree_arg (d : Stores.Decoded s p) :
    s.getMem 4320 >>> (28 : Nat) = word p.2.2.2.val := by
  have first : word p.1.val >>> (28 : Nat) = 0 := by
    rw [← BitVec.toNat_inj, word, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, show (0 : Word).toNat = 0 from rfl]
    omega
  have col : (word p.2.1.val <<< (9 : Nat)) >>> (28 : Nat) = 0 := by
    rw [← BitVec.toNat_inj, word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (0 : Word).toNat = 0 from rfl]
    omega
  have pos : (word p.2.2.1.val <<< (19 : Nat)) >>> (28 : Nat) = 0 := by
    rw [← BitVec.toNat_inj, word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (0 : Word).toNat = 0 from rfl]
    omega
  have row : (word p.2.2.2.val <<< (28 : Nat)) >>> (28 : Nat) = word p.2.2.2.val := by
    simp only [← BitVec.toNat_inj, word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  rw [d.packed, Stores.packCoords, BitVec.ushiftRight_or_distrib,
    BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_or_distrib]
  change (word p.1.val >>> (28 : Nat)) ||| ((word p.2.1.val <<< (9 : Nat)) >>> (28 : Nat)) |||
    ((word p.2.2.1.val <<< (19 : Nat)) >>> (28 : Nat)) |||
      ((word p.2.2.2.val <<< (28 : Nat)) >>> (28 : Nat)) = _
  rw [first, col, pos, row]
  exact BitVec.zero_or

def target (o : Opened) := (o.siblings.headD 0).toNat % 55304
def field143 (o : Opened) := (o.siblings.headD 0).toNat / 55304

/-- Decreasing wire addresses are filled from the farthest sibling
to the one immediately above the leaf sibling. -/
def StripFields (p : Place) (o : Opened) (u : MachineState) : Prop :=
  ∀ q, q < topCount (profile p) →
    let x := (o.siblings.getD (topCount (profile p) - q) 0).toNat
    ∃ bound : x < 131 * 2^120,
      let f := Wire.pathField (profile p) (slot q) x bound
      words u (addr (slot q)) = (low f.val, high f.val)

theorem Linked.fields (h : Linked s S t p o) (table : PathData.Table s)
    (out : Output p.2.2.2.val s u) : StripFields p o u := by
  intro q hq
  have count := PathWire.top_count p
  have take := h.path.read (topCount (profile p) - q) (by omega)
  refine ⟨take.bound, ?_⟩
  have strip := PathWire.top_strip table out hq
  unfold PathWire.enc PathWire.topNode PathWire.words at strip
  rw [show topCount (profile p) - (q+1) + 1 = topCount (profile p) - q by omega] at strip
  have eq := PathWire.encoded_field (profile p) (slot q) _ _ (take.read.trans_lt take.bound)
  dsimp only [Wire.pathField] at eq ⊢
  rw [take.read] at eq
  exact strip.trans eq

/-- Output of the opening at the HT2 tree call. Retain the original
machine frame so that later path writes can be composed as before. -/
structure AtHT2 (s u : MachineState) (S : OpenScan) (t : Top2752 S.toScan)
    (p : Place) (o : Opened) : Prop where
  opened : Linked s S t p o
  out : Output p.2.2.2.val s u
  frame : PathFrame s u
  tree : u.getReg .x11 = word o.index
  nonce : (u.getMem 0x70cd8).toNat = o.nonce
  token : (u.getMem (if o.index < 256 then 5000 else 4992)).toNat = Top.token o.other
  opposite : value (u.getMem 0x70d08) (u.getMem 0x70d10) = Top.quotient o.other
  carry : (u.getMem 0x18f0).toNat = target o
  quotient : value (u.getMem 0x70d68) (u.getMem 0x70d70) = field143 o
  strip : StripFields p o u

theorem Linked.at_ht2 (h : Linked s S t p o) (d : Stores.Decoded s p)
    (saved : TopTokens.Stored s (S.pair t.out)) (table : PathData.Table s)
    (out : Output p.2.2.2.val s u) (frame : PathFrame s u) : AtHT2 s u S t p o := by
  refine ⟨h, out, frame, ?_, ?_, ?_, ?_, ?_, ?_, h.fields table out⟩
  · rw [out.index, tree_arg d, h.index]
  · rw [out.leafNonce]
    exact h.path.nonce
  · rw [h.index, out.frame _ (by split <;> unfold Protected <;> decide)]
    exact h.token saved
  · rw [out.oppositeLo, out.oppositeHi]
    exact h.quotient saved
  · rw [out.target, h.label, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · rw [out.lo, out.hi, h.label]
    have := h.head.2.bound
    simp only [value, field143, low, high, word, BitVec.toNat_ofNat]
    omega

/-- Exact bounds for the three fixed fields, together with a check
that the target and stored quotient recover the complete first node. -/
theorem AtHT2.fixed (r : AtHT2 s u S t p o) :
    (u.getMem 0x70cd8).toNat < 5 ∧
    value (u.getMem 0x70d08) (u.getMem 0x70d10) < 2^62 * 190214365 ∧
    value (u.getMem 0x70d68) (u.getMem 0x70d70) < 2^101 * 1242 ∧
    (u.getMem 0x18f0).toNat < 55304 ∧
    (u.getMem 0x18f0).toNat + 55304 * value (u.getMem 0x70d68) (u.getMem 0x70d70) =
      (o.siblings.headD 0).toNat := by
  rw [r.nonce, r.opposite, r.quotient, r.carry]
  refine ⟨r.opened.path.small, Top.quotient_lt r.opened.root.bound, ?_,
    Nat.mod_lt _ (by decide), Nat.mod_add_div _ _⟩
  have := r.opened.head.2.bound
  unfold field143
  omega

/-- HT2 supplies offers for layer three. Only preservation of the
target word from tree entry to the callback is needed for this test. -/
theorem AtHT2.match_iff (r : AtHT2 s u S t p o) {v : MachineState}
    (keep : v.getMem 0x18f0 = u.getMem 0x18f0) :
    OfferUpper.Match .three v ↔
      (OfferZero.input v).toNat < Uniform2752.CountScreen.Draw.cutoff 3 ∧
      OfferUpper.quotient .three v % 55304 = target o := by
  rw [OfferUpper.Match, keep, r.carry]
  rfl

/-- The ideal leaf is present with the expected chain widths whenever
the retained state comes from the ideal cache program. -/
theorem AtHT2.cached_leaf (r : AtHT2 s u S t p o) {h : Hash} {sk : SecretKey}
    (e : evalWithAnswerFn h (Top.cached S.toScan sk) = some t) :
    t.leaves[o.index]? = some o.leaf ∧ o.leaf.length = 22 ∧
      ∀ c < 22, (o.leaf.getD c []).length = Top.width c ∧ Top.Small (o.leaf.getD c []) := by
  obtain ⟨_, size, shape⟩ := Top.cached_leaves S.toScan sk h (t := t) e
  exact r.opened.leaf_at size shape

theorem execute (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (d : Stores.Decoded s p) (heap : Copied s (S.chosen t.out))
    (saved : TopTokens.Stored s (S.pair t.out)) (table : PathData.Table s) :
    ∃ o u n c, AtHT2 s u S t p o ∧ Steps image s n c u ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      ∀ fuel, Riscv.execute image (fuel + n) s =
        (fun e : Execution => e.charge c 0) <$> Riscv.execute image fuel u := by
  obtain ⟨o, h⟩ := heap.opened p
  obtain ⟨u, n, c, run, steps, cycles, out, frame⟩ :=
    to_ht2_framed pc base p.2.2.2.isLt d.row d.cursor heap.children table.top
  exact ⟨o, u, n, c, h.at_ht2 d saved table out frame, run, steps, cycles, run.execute⟩

#print axioms Linked.fields
#print axioms Linked.at_ht2
#print axioms AtHT2.fixed
#print axioms AtHT2.match_iff
#print axioms AtHT2.cached_leaf
#print axioms execute
end Alias29.U2752.Signer.Scan.HT3.Opening
