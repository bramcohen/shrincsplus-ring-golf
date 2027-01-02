import SignOwnerFields
import SignPackFields

/-! Opening reads selectors, links and marks through the preceding
owner path writes. Its inputs can therefore be stated at owner return. -/
namespace Alias29.U2752.Signer.Scan.OwnerCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3 (dst)
open OwnerPath (Height height)
open Lower (Pairs)
open Reveal (atN_nat digit lowerValue)
open Reveal.Opening (Row Node half quarter)
open PackValue (inputs triple)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {r k : Nat} {l : Height} {p : Pairs}

/-- The strip ends at the first path field when the opening guard accepts. -/
theorem below (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (a : Word) (small : a.toNat < 0x70d80) (other : a ≠ 0x1908) : t.getMem a = s.getMem a := by
  apply out.frame a other
  apply OwnerPath.untouched_of_outside (by omega)
  rw [count]
  exact .inl small

private theorem above (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (a : Word) (big : 0x80000 ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply out.frame a (by intro e; rw [e] at big; exact absurd big (by decide))
  apply OwnerPath.untouched_of_outside (by omega)
  right
  rw [OwnerPath.dst_nat (by omega)]
  omega

/-- All data read by the opening, including the unused nonce limbs,
coincides with the view at the selected tip before the path writes. -/
theorem view (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (ok : Reveal.Opening.Ready (tip r p s)) :
    Reveal.Opening.Ready t ∧ ∀ i, i < 180 → replacement t i = replacement (tip r p s) i := by
  let v := tip r p s
  have root : t.getReg .x17 = v.getReg .x17 := out.child
  have high (a : Word) (ha : 0x80000 ≤ a.toNat) : t.getMem a = v.getMem a :=
    above out count a ha
  have byte (a : Row) : t.getByte a.slot = v.getByte a.slot := by
    unfold MachineState.getByte
    rw [below out count _ (by cases a <;> decide) (by cases a <;> decide)]
    rfl
  have child (a : Row) (z : Word) (hz : Node z) (b : Bool) :
      a.child t z b = a.child v z b := by
    unfold Row.child MachineState.getWord32
    rw [high _ (hz.link a b).2]
  have children (a : Row) (z : Word) (hz : Node z) :
      a.chosen t z = a.chosen v z ∧ a.sibling t z = a.sibling v z := by
    unfold Row.chosen Row.sibling Row.side
    rw [byte,child a z hz,child a z hz]
    exact ⟨rfl,rfl⟩
  have hs := children .half _ ok.tip
  have qs := children .quarter _ ok.selectedHalf
  have h : half t = half v := by rw [half,root]; exact hs.1
  have q : quarter t = quarter v := by rw [quarter,h]; exact qs.1
  have recEq (z : Word) (hz : Node z) :
      Reveal.Opening.record t z = Reveal.Opening.record v z := by
    have keep (j : Word) (hj : j.toNat ≤ 40) : t.getMem (z+j) = v.getMem (z+j) := by
      apply high
      have := hz.min
      have := hz.max
      rw [BitVec.toNat_add]
      omega
    rw [Reveal.Opening.record,keep 24 (by decide),keep 32 (by decide),keep 40 (by decide)]
    rfl
  have dg (i : Nat) (hi : i < 21) : digit t i = digit v i := by
    apply below out count
    · rw [atN_nat (by omega)]
      omega
    · rw [ne_eq,← BitVec.toNat_inj,atN_nat (by omega),show (0x1908:Word).toNat = 0x1908 from rfl]
      omega
  have mark (i : Nat) (hi : i < 21) :
      lowerValue t (Reveal.Zero.mark t i) = lowerValue v (Reveal.Zero.mark v i) := by
    have same : Reveal.Zero.mark t i = Reveal.Zero.mark v i := by
      rw [Reveal.Zero.mark,dg i hi]; rfl
    have keep (j : Word) (hj : j.toNat ≤ 16) :
        t.getMem (Reveal.Zero.mark v i+j) = v.getMem (Reveal.Zero.mark v i+j) := by
      apply high
      rw [Reveal.Zero.mark,BitVec.toNat_add,atN_nat (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    have low : t.getMem (Reveal.Zero.mark v i) = v.getMem (Reveal.Zero.mark v i) := by
      simpa only [show Reveal.Zero.mark v i + 0 = Reveal.Zero.mark v i from
        BitVec.add_zero _] using keep 0 (by decide)
    rw [same,lowerValue,low,keep 8 (by decide),keep 16 (by decide)]
    rfl
  constructor
  · refine ⟨out.base,root.symm ▸ ok.tip,?_,h.symm ▸ ok.selectedHalf,?_,
      q.symm ▸ ok.selectedQuarter,?_,fun i hi => ?_⟩
    · intro a; rw [Row.bit,byte]; exact ok.selector a
    · rw [root,hs.2]; exact ok.adjacentHalf
    · rw [h,qs.2]; exact ok.adjacentQuarter
    · rw [dg i hi]; exact ok.digits i hi
  · change ∀ i, i < 180 → replacement t i = replacement v i
    intro i _
    have nc : t.getWord32 (quarter v+48) = v.getWord32 (quarter v+48) := by
      have lo := (ok.selectedQuarter.link .quarter false).2
      change 0x80000 ≤ (alignToDword (quarter v + 0 + 48)).toNat at lo
      rw [show quarter v + 0 = quarter v from BitVec.add_zero _] at lo
      unfold MachineState.getWord32
      rw [high _ lo]
    rw [replacement,replacement,root,hs.2,recEq _ ok.adjacentHalf,h,qs.2,
      recEq _ ok.adjacentQuarter,q,nc,below out count 0x70d00 (by decide) (by decide),
      below out count 0x70cf8 (by decide) (by decide)]
    by_cases valid : 48 ≤ i ∧ i < 69
    · rw [mark (i-48) (by omega)]; rfl
    · rw [if_neg valid,if_neg valid]; rfl

theorem assembled (out : OwnerPath.Output l r k p s t) (count : k + height l = 36)
    (ok : Reveal.Opening.Ready (tip r p s)) :
    ∃ u, Steps image t 381 444 u ∧ Reveal.Opening.PackedInput t u ∧
      inputs u.mem = fields l r p s ∧ u.getMem 0x1900 = s.getMem 0x1900 ∧
      u.getReg .x10 = s.getMem 0x1900 := by
  obtain ⟨ready,reads⟩ := view out count ok
  have size := OwnerPath.bound l
  have cur := (out.matches (by unfold height at count; omega)).mpr count
  obtain ⟨u,steps,h⟩ := Reveal.Opening.run out.pc cur ready
  have prof := below out count 0x1900 (by decide) (by decide)
  refine ⟨u,steps,h,?_,(h.keeps _ (.inl (by decide))).trans prof,h.profile.trans prof⟩
  unfold inputs fields
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  rw [afterOpening h lt,reads i lt,afterPath out count lt]

end Alias29.U2752.Signer.Scan.OwnerCodec
