import SignLogCapMomentTopTrace2752
import SignLogCapMomentTopRetarget2752
import SignLogCapLowerSupply2752
import SignLogCapOwnerClose2752

/-! Assembly of the keyed witness from its outstanding top and owner suppliers. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 18000

theorem witness_at_tree0_mark0_of_suppliers {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (top_price : let z := initialState SignerLog.sub .sign (sk, x.1)
      ∃ post, FixedSegment SignerLog.image (hashOf x) post
        (Signer.Entry.treeState z) 609051 4408522852 ∧ ∀ v, post v → v.pc = 0x1010)
    (owner_walk : let z := initialState SignerLog.sub .sign (sk, x.1)
      ∀ i j, OwnerStart.Walk z (treeK sk x) (hashOf x) (markK sk x) i j) :
    let z := initialState SignerLog.sub .sign (sk, x.1)
    FixedSegment SignerLog.image (hashOf x)
      (PackedTopBack z (treeK sk x) (markK sk x))
      (Signer.Entry.treeState z) 609051 4408522852 ∧
      (∀ i j l, CountedSupply z (treeK sk x) (hashOf x) (markK sk x) i j l) ∧
      (∀ i j, OwnerWithDecode z (treeK sk x) (hashOf x) (markK sk x) i j) := by
  obtain ⟨post, seg, ends⟩ := top_price
  obtain ⟨n, live, packed⟩ := keyed_top_packed sk x
  exact ⟨live.retarget_fixedSegment packed seg ends,
    SignerLog.Scan.Offers.lower_supply _ _ _ _,
    fun i j => OwnerStart.owner (owner_walk i j)⟩

#print axioms witness_at_tree0_mark0_of_suppliers
end Alias29.U2752.LogCap.Price
