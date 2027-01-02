import SignHT3SavedPaid
import SignLogA5History2752
import SignHT3SavedSource

/-! Paid launch from two bounds on the tree's source records.
See SignLogA5Launch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Images.FieldTree.Sr (VT)
open Alias29.U2752.Signer.Scan
open HT3.Opening (Original Roots)
open Attached.Route (HeadTrail)
open Uniform2752.Digest (Place)
open Uniform2752
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

structure TopBounds (tree : MachineState) : Prop where
  nonce : ∀ i : ℕ, 412 ≤ i → i < 824 →
    (extractWord32 (tree.getMem (Signer.SaveTop.source tree i + 16)) 0).toNat < 5
  sibling : ∀ i : ℕ, 2 ≤ i → i < 824 →
    let a := Signer.SaveTop.source tree i
    HT3.value (tree.getMem a) (tree.getMem (a+8)) < 131 * 2^120

variable {tree : MachineState} {c : VT × VT}

private theorem sourceAt (r : HT3.Opening.Roots tree c) (i : ℕ) (lo : 2 ≤ i) (hi : i < 824) :
    ∃ v, Original tree i v := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases two : i = 2
    · subst i; exact ⟨_, r.left⟩
    by_cases three : i = 3
    · subst i; exact ⟨_, r.right⟩
    obtain ⟨v, e⟩ := ih (i/2) (by omega) (by omega) (by omega)
    cases v with
    | low x n => rw [Original] at e; have := e.2.1; omega
    | up x a b =>
      rw [Original] at e
      obtain ⟨_, _, _, l, r⟩ := e
      rcases show 2 * (i/2) = i ∨ 2 * (i/2) + 1 = i by omega with left | right
      · exact ⟨a, left ▸ l⟩
      · exact ⟨b, right ▸ r⟩

theorem boundsOfRoots (roots : HT3.Opening.Roots tree c) : TopBounds tree := by
  constructor
  · intro i lo hi
    obtain ⟨v,orig⟩ := sourceAt roots i (by omega) hi
    cases v with
    | low x n =>
      rw [Original] at orig
      rw [orig.2.2.2.2]
      exact orig.2.2.2.1
    | up x a b =>
      rw [Original] at orig
      have := orig.2.2.1
      omega
  · intro i lo hi
    obtain ⟨v,orig⟩ := sourceAt roots _ lo hi
    have lab := Original.label orig
    have b := lab.bound
    rw [← lab.read,Signer.TopTokens.child,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt
        (tree.getMem (Signer.SaveTop.source tree i)).isLt,
      Nat.shiftLeft_eq,Nat.add_comm] at b
    exact b

private theorem decodedBounds {d : MachineState} (bounds : TopBounds tree)
    (saved : SavedPath.Data tree d) (r : ℕ) (hr : r < 412) :
    (HT3.nonceValue d r).toNat < Wire.leafNonceR 3 ∧ HT3.label d r < 131 * 2^120 := by
  constructor
  · obtain ⟨lo,hi⟩ := HT3.leaf_bounds hr
    have leaf := saved.saved (HT3.leaf r) (by omega) hi
    rw [HT3.nonceValue,BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide)]
    change (extractWord32 (d.getMem (Signer.SaveTop.slot (HT3.leaf r)+16)) 0).toNat < 5
    rw [leaf.leaf lo]
    exact bounds.nonce _ lo hi
  · obtain ⟨lo,hi⟩ := HT3.sibling_bounds hr (Nat.zero_le _)
    have peer := saved.saved _ lo hi
    change HT3.value (d.getMem (Signer.SaveTop.slot (HT3.sibling r 0)))
      (d.getMem (Signer.SaveTop.slot (HT3.sibling r 0)+8)) < _
    rw [peer.low,peer.high]
    exact bounds.sibling _ lo hi

theorem decodedSiblings {p : Place} {d : MachineState} (bounds : TopBounds tree)
    (saved : SavedPath.Data tree d) : PathWire.TopSiblings p d := by
  intro j hj
  have count := PathWire.top_count p
  let depth := PathWire.topCount (PathWire.profile p) - (j+1) + 1
  have lim : depth ≤ HT3.top p.2.2.2.val := by unfold depth; omega
  obtain ⟨lo,hi⟩ := HT3.sibling_bounds p.2.2.2.isLt lim
  have peer := saved.saved _ lo hi
  let a := Signer.SaveTop.slot (HT3.sibling p.2.2.2.val depth)
  change HT3.value (d.getMem a) (d.getMem (a+8)) < _
  unfold a
  rw [peer.low,peer.high]
  exact bounds.sibling _ lo hi

theorem launchOfBounds (x : Paid) (bank : TopBank x.old) (bounds : TopBounds x.tree) :
    ∃ d w z c, Steps image x.t z c w ∧ z ≤ 5833 ∧ c ≤ 6058 ∧ Launch x d w := by
  obtain ⟨d,decode,hit⟩ := x.scan.attached x.selected x.paying
  have carry := x.scan.carry
  obtain ⟨w,l,c,walk,len,cap,out,path⟩ := ht3_run hit carry.path.children carry.path.table.top
  have saved := hit.saved carry.path
  have req := x.scan.initial_request (x.sk,x.m) (legacy_initial (x.sk,x.m)) x.paying
    decode hit out path
  obtain ⟨nonce,label⟩ := decodedBounds bounds saved _ x.p.2.2.2.isLt
  refine ⟨d,w,_,_,decode.trans walk,by omega,by omega,
    decodedSiblings bounds saved,bank.move ((HT3.Opening.attached_kept hit).trans (HT3.Opening.output_kept out)),
    decode,hit,saved.table,out,path,
    req,?_,?_,?_,?_,nonce,label⟩
  · exact allCounts.preserve carry.counts fun q hq =>
      LogCap.ht2_counts_word hit out q hq.bounds.1 hq.bounds.2
  · exact fun i => carry.pads _ (.inr ⟨i,rfl⟩)
  · exact fun q hq => (decode_pack hit q (.inl (.inl hq))).trans (carry.pads q (.inl hq))
  · obtain ⟨p,_,stored,left,right⟩ := carry.stored
    unfold HeadTrail.other
    try dsimp only
    unfold HT3.opposite
    split
    · change HT3.value (d.getMem 5024) (d.getMem 5032) < _
      rw [decode_pack hit 5024 (.inr (by unfold LogCap.RootQuotientWord; decide)),
          decode_pack hit 5032 (.inr (by unfold LogCap.RootQuotientWord; decide))]
      exact lt_of_eq_of_lt stored.rightQuotient right
    · change HT3.value (d.getMem 5008) (d.getMem 5016) < _
      rw [decode_pack hit 5008 (.inr (by unfold LogCap.RootQuotientWord; decide)),
          decode_pack hit 5016 (.inr (by unfold LogCap.RootQuotientWord; decide))]
      exact lt_of_eq_of_lt stored.leftQuotient left

#print axioms sourceAt
#print axioms decodedBounds
#print axioms boundsOfRoots
#print axioms decodedSiblings
#print axioms launchOfBounds
#print axioms sourceAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
