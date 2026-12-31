import VerifierParent2752
import VerifierLayerDraw2752
namespace Alias29.U2752.Verifier.DrawEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Accepted)
open Uniform2752.CountScreen.Draw (read decode)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
open Alias29.Images.FieldTree.Sr (wireHWots)
def tree (a : Accepted) (l : Fin 4) : Word :=
 let v := RingDigits.positions a
 let pos := BitVec.ofNat 64 v.1.val ||| (BitVec.ofNat 64 v.2.1.val <<< (9 : Nat)) |||
  (BitVec.ofNat 64 v.2.2.1.val <<< (19 : Nat)) ||| (BitVec.ofNat 64 v.2.2.2.val <<< (28 : Nat))
 pos >>> LayerDraw.shift l
def leaf (a : Accepted) (l : Fin 4) :=
 let v := RingDigits.positions a
 [v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val].getD l.val 0
def request (a : Accepted) (l : Fin 4) (p : Pair) :=
 wireHWots l.val (tree a l).toNat (leaf a l) 0 (p.1.setWidth 129) (p.2.setWidth 129)
structure Data (s : MachineState) (a : Accepted) : Prop where
 control : LayerDraw.Rows s
 bank : RankFront.Loaded s
 address : ∀ l, LayerDraw.tree s l = tree a l ∧ (LayerDraw.leaf s l).toNat = leaf a l ∧
  (LayerDraw.leaf s l).toNat < 4096
variable {s t u v : MachineState} {a : Accepted} {l : Fin 4} {p : Pair}
 {k : Fin 4} {sig : Wire.Sig2752 k} {i j : Fin 36} {n : Nat}
theorem Data.of_loader {kg sg : Image} {input : ShrincsGolf.Input size .verify}
  (d : RingDigits.AtUnpack u t a)
  (low : ∀ q : Word, 4320 ≤ q.toNat → q.toNat ≤ 4352 → s.getMem q = t.getMem q)
  (high : ∀ q : Word, rows ≤ q.toNat → s.getMem q =
    (initialState (submission kg sg image) .verify input).getMem q) :
  Data s a := by
 refine ⟨(LayerDraw.initial kg sg input).keep (fun q lo _ => high q lo),
  (tables kg sg input).keep ?_,LayerDraw.addresses d low⟩
 intro q lo _
 exact high q ((by decide : rows ≤ RankFront.start).trans lo)
theorem Data.keep (d : Data s a)
  (low : ∀ q : Word, 4320 ≤ q.toNat → q.toNat ≤ 4352 → t.getMem q = s.getMem q)
  (high : ∀ q : Word, rows ≤ q.toNat → t.getMem q = s.getMem q) :
  Data t a := by
 refine ⟨d.control.keep (fun q lo _ => high q lo),
  d.bank.keep (fun q lo _ => high q ((by decide : rows ≤ RankFront.start).trans lo)),?_⟩
 intro l
 have leafAt : LayerDraw.leaf t l = LayerDraw.leaf s l := by
  apply low <;> rw [BitVec.toNat_ofNat] <;> omega
 have treeAt : LayerDraw.tree t l = LayerDraw.tree s l := by
  rw [LayerDraw.tree,low _ (by decide) (by decide),LayerDraw.tree]
 rw [leafAt,treeAt]
 exact d.address l
structure Entry (s : MachineState) (a : Accepted) (l : Fin 4) (p : Pair) : Prop where
 data : Data s a
 draw : LayerDraw.Entry s l p
theorem enter (o : Order.AtDraw u v l.val p) (d : Data u a) : Entry v a l p := by
 have kept := d.keep (fun q _ _ => o.mem q) (fun q _ => o.mem q)
 refine ⟨kept, ⟨⟨o.toPairAt.toNodes,kept.control,(kept.address l).2.2⟩,o.pc,?_,o.control⟩⟩
 rw [← o.layer,BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem Entry.query (e : Entry s a l p) : LayerDraw.query s l p = request a l p := by
 obtain ⟨tr,lf,_⟩ := e.data.address l
 rw [e.draw.toInput.wire,tr,lf]
 rfl
#print axioms Data.of_loader
#print axioms enter
end Alias29.U2752.Verifier.DrawEntry
