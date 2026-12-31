import Uniform2752FinalPProductScalarV2
import Uniform2752FinalPProductCellCommon
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
namespace Uniform2754.ChainDetailed.Product
def natBankEmpty : ℕ → CellCommon.NatBank
 | 0 => .zero 0
 | d + 1 =>
     let sub := natBankEmpty d
     .bit sub sub
def natBankSet : CellCommon.NatBank → ℕ → ℕ → CellCommon.NatBank
 | .zero _, _, v => .zero v
 | .bit l r, n, v =>
     if n % 2 == 0 then .bit (natBankSet l (n / 2) v) r
     else .bit l (natBankSet r (n / 2) v)
def triRank28 (k m : ℕ) : ℕ :=
 (k * (59 - k)) / 2 + m
def unpackRowToBank : ℕ → ℕ → ℕ → ℕ → CellCommon.NatBank → CellCommon.NatBank
 | 0, _, _, _, bk => bk
 | rem + 1, baseIdx, i, z, bk =>
    let limb := z % R768
    let bk' := if limb == 0 then bk else natBankSet bk (baseIdx + i) limb
    unpackRowToBank rem baseIdx (i + 1) (z / R768) bk'
def buildShapeLowBank (bankDepth treeDepth : ℕ) (kt : KeyTree) (s : ℕ)
    (p : Uniform2754.Small.Packed.Dense.Plane) : CellCommon.NatBank :=
 let col := collapsePlane treeDepth kt (planeSide s) p
 let mMax (k : ℕ) : ℕ := if s == 0 then 1 else 29 - k
 foldRange (fun bk1 k =>
  let itK := scaleTreeCenter k treeDepth kt col.2
  foldRange (fun bk2 m =>
   let z := (IntTree.eval (polyEntrant768 m) treeDepth kt itK).toNat
   let baseIdx := (if s == 0 then k else triRank28 k m) * 29
   unpackRowToBank (k + m + 1) baseIdx 0 z bk2)
   bk1 (mMax k))
  (natBankEmpty bankDepth) 29
theorem collapsedRows768_of_parts {depth : ℕ} {kt : KeyTree}
  {collapsed : Bool × IntTree} {fl : Uniform2754.Small.Packed.Low} {s : ℕ}
  (hwf : KeyTree.wf depth kt = true)
  (hcol : collapsed.1 = true)
  (hrows : ∀ k < 29, checkCenterRow768 depth kt collapsed.2 fl s k = true) :
  checkCollapsedRows768 depth kt collapsed fl s = true := by
 unfold checkCollapsedRows768
 have hall : (List.range 29).all
   (fun k => checkCenterRow768 depth kt collapsed.2 fl s k) = true :=
  List.all_eq_true.mpr fun k hk => hrows k (List.mem_range.mp hk)
 rw [hwf, hcol, hall]
 rfl
theorem cellScalar_of_parts {fl : Uniform2754.Small.Packed.Low}
  {q u : ℕ} {valT : ℕ → ℕ → ℕ} {scalar0 : ℕ → ℕ} {cellRad : ℕ → ℕ → ℕ → ℕ}
  (hseed : ((List.range (q + 1)).all fun k' =>
    natLeBool (Uniform2754.ChainGuard.seed k' (q - k')) (valT 11 k')) = true)
  (hblk : ∀ b < 11, checkBlockStep fl q u b (valT b) (valT (b + 1)) = true)
  (hroot : ((List.range (q + 1)).all fun k' =>
    if natLeBool 9 k' then natLeBool (valT 0 k') (scalar0 k') else true) = true)
  (hrad : checkCellRadii fl q u valT cellRad = true) :
  checkCellScalar fl q u valT scalar0 cellRad = true := by
 unfold checkCellScalar
 have hsteps : ((List.range 11).all fun b =>
   checkBlockStep fl q u b (valT b) (valT (b + 1))) = true :=
  List.all_eq_true.mpr fun b hb => hblk b (List.mem_range.mp hb)
 rw [hseed, hsteps, hroot, hrad]
 rfl
#print axioms collapsedRows768_of_parts
#print axioms cellScalar_of_parts
end Uniform2754.ChainDetailed.Product
