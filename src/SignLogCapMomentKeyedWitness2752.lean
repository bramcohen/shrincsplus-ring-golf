import SignLogCapMomentTopTrace2752
import SignLogCapMomentTopRetarget2752
import SignLogCapTotalTermination2752

/-! The keyed top witness with the remaining owner-walk checklist premise. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 18000

theorem witness_at_tree0_mark0 {D : Finset Query} (sk : SecretKey) (x : Sample D)
    (owner_walk : Reserve.WalkAtTop (hashOf x) (sk, x.1)) :
    let z := initialState SignerLog.sub .sign (sk, x.1)
    FixedSegment SignerLog.image (hashOf x)
      (PackedTopBack z (treeK sk x) (markK sk x))
      (Signer.Entry.treeState z) 609051 7299987591 ∧
      (∀ i j l, CountedSupply z (treeK sk x) (hashOf x) (markK sk x) i j l) ∧
      (∀ i j, OwnerWithDecode z (treeK sk x) (hashOf x) (markK sk x) i j) := by
  obtain ⟨_, live, packed⟩ := keyed_top_packed sk x
  have priced := BootProof.common_price sk x.1 (hashOf x)
  have top := live.retarget_fixedSegment packed priced (fun _ pc => pc)
  exact ⟨top, SignerLog.Scan.Offers.lower_supply _ _ _ _,
    fun i j => OwnerStart.owner (owner_walk (treeK sk x) (markK sk x) top i j)⟩

theorem keyed_top_const {D : Finset Query} (sk : SecretKey) {i : Nat} {x y : Sample D}
    (same : transcript SignerLog.sub sk (treeK sk) (markK sk) (topTree sk) i x =
      transcript SignerLog.sub sk (treeK sk) (markK sk) (topTree sk) i y)
    (message : x.1 = y.1) : treeK sk x = treeK sk y ∧ markK sk x = markK sk y :=
  ⟨keyedView_const SignerLog.sub sk (treeK sk) (markK sk) (treeF sk) (topTree sk) same message,
    keyedView_const SignerLog.sub sk (treeK sk) (markK sk) (markF sk) (topTree sk) same message⟩

#print axioms keyed_top_const
#print axioms witness_at_tree0_mark0
end Alias29.U2752.LogCap.Price
