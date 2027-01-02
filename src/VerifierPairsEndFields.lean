import VerifierPlainResult
import VerifierAbsorbGroups
import VerifierAbsorbFields

/-! Read each absorbing mark from the typed signature. The final
HT3 tip is field 133 and has a distinct split on the wire. -/
namespace Alias29.U2752.Verifier.PairsEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1100000

variable {k : Fin 4}

def tip (w : Wire.Sig2752 k) (l : Fin 4) (i : Fin 9) :=
  let j := LayerFields.index l (Absorb.index l i.val)
  if h : j < 131 then (w.marks ⟨j,h⟩).val else w.lastTip.val

theorem tip_lt (w : Wire.Sig2752 k) (l : Fin 4) (i : Fin 9) : tip w l i < 131 * 2^121 := by
  dsimp only [tip]
  split
  · rename_i h
    exact (w.marks ⟨_,h⟩).isLt
  · exact w.lastTip.isLt

variable {s : MachineState} {l : Fin 4} {w : Wire.Sig2752 k}

theorem read (r : Unpack.Records s w) (l : Fin 4) (i : Fin 9) :
    Plain.field s l (Absorb.index l i.val) = tip w l i := by
  let j := LayerFields.index l (Absorb.index l i.val)
  have size := (Plain.size l).2
  have span : ∀ a : Fin 4, 48 ≤ Plain.first a ∧ Plain.first a ≤ 112 := by decide
  have limits := span l
  have upper : j ≤ 131 := by unfold j LayerFields.index Absorb.index; omega
  have ptr : Plain.record l (Absorb.index l i.val) = Combine.slot 0x2020 j := by
    apply congrArg (BitVec.ofNat 64)
    unfold j LayerFields.index
    omega
  rw [Plain.field,ptr]
  dsimp only [tip]
  split
  · rename_i h
    exact (r.fixed.marks ⟨j,h⟩).field
  · rename_i h
    have top : j = 131 := Nat.le_antisymm upper (Nat.le_of_not_lt h)
    rw [top]
    exact r.fixed.lastTip.field

theorem fields (r : Unpack.Records s w) (l : Fin 4) : Absorb.Fields s l := by
  intro i
  rw [read r]
  exact tip_lt w l i

/-- The nine ordered updates below use only the digest address,
the decoded digits and the mark fields. -/
def append (h : Hash) (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4)
    (v : Draw.Entry l.val) (i : Fin 9) (ys : Ends) :=
  let addr : FoldRound.Address :=
    ⟨l.val,(DrawEntry.tree a l).toNat,DrawEntry.leaf a l,Absorb.index l i.val⟩
  Absorb.put ys (Absorb.index l i.val)
    (Absorb.ideal h l i ys addr (Absorb.start l v i) (Absorb.digit l v i)
      (BitVec.ofNat 129 (tip w l i)))

def endpoints (h : Hash) (a : Accepted) (w : Wire.Sig2752 k) (l : Fin 4) (v : Draw.Entry l.val) :=
  (List.finRange 9).foldl (fun ys i => append h a w l v i ys) (FirstPlain.endpoints h a w l v)

private theorem join {α : Type} (f : Fin 9 → α → α) (seed : α) :
    let group := fun (g : Absorb.Tier) (ys : α) (m : Nat) =>
      (List.range m).foldl (fun zs j =>
        if hi : g.head.val+j < 9 then f ⟨g.head.val+j,hi⟩ zs else zs) ys
    group .last (group .middle (group .first seed 4) 2) 3 =
      (List.finRange 9).foldl (fun ys i => f i ys) seed := by rfl

theorem ends {a : Accepted} (d : DrawEntry.Data s a) (r : Unpack.Records s w) (h : Hash)
    (l : Fin 4) (v : Draw.Entry l.val) :
    Absorb.allEnds h s l v (FirstPlain.endpoints h a w l v) = endpoints h a w l v := by
  obtain ⟨tree,leaf,_⟩ := d.address l
  have eq : Absorb.appendEnd h s l v = append h a w l v := by
    funext i ys
    simp only [Absorb.appendEnd,Absorb.result,Absorb.address,tree,leaf,Absorb.markNode,
      Plain.marks,read r,append]
  simp only [Absorb.allEnds,Absorb.ends,eq,endpoints]
  exact join _ _

end Alias29.U2752.Verifier.PairsEnd
