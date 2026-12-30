import Uniform2752NonceVisitSlots

/-! Recover projected label membership and selected child slots. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')


open Physical (Slot nextSlot child)
open Installed (MiddleVisit Supplier.Var Menu)
variable {p : P} {L : Vectors} {m : Menu Var} {g : Hash} {o : Owner p} {t : Fin 6}

theorem Vectors.projectedMem (yes : L.success p) {s : Slot} (pos : s.p = widen (packed p))
    {d : Fin 8} (dec : Block.decode p s = some ⟨o,t,d⟩)
    (i : Rank p t) (mem : yes.choose.2.2.present o t i) :
    wireLabel (L p o t d i) ∈ L.lookup s := by
  let a : Reading p := yes.choose
  let b := a.2.2.block True (fun _ _ => none)
  rw [L.lookupAt p s pos,Vectors.observe,dif_pos yes]
  change _ ∈ (b.observe a.2.1 s).1
  rw [Block.observe,dec]
  have hi : i ∈ b.live o t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩
  exact List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,projectedLabel yes.choose_spec o t i mem d⟩

theorem Vectors.isSelected (act : L.reads.requests.cache.active p) {s : Slot}
    (pos : s.p = widen (packed p)) {c : Block.Column p} (dec : Block.decode p s = some c) :
    (L.reads.requests.cache.selected s).isSome := by
  have ok : Installed.Supplier.VariableSlot s := by
    by_contra hn
    rw [Block.decode,if_neg hn] at dec
    contradiction
  rw [Installed.Supplier.Cache.selected,dif_pos ok,if_pos (L.validAt act pos dec)]
  rfl

def branchIndex (h : t.val < 2) (i : Rank p t) (b : Bool) : Rank p (Width.child t h b) :=
  ⟨Width.coord i.val b,Width.fits _ _ h i b⟩

theorem Snapshot.presentBranch {r : Snapshot p} (h : t.val < 2) (i : Rank p t)
    (mem : r.present o t i) (b : Bool) :
    r.present o (Width.child t h b) (branchIndex h i b) := by
  rw [Snapshot.present,dif_pos h] at mem
  have no : ¬ (Width.child t h b).val < 2 := by simp only [Width.child]; omega
  rw [Snapshot.present,dif_neg no]
  exact (mem.choose_spec.2 b).1

theorem decodeChild (h : t.val < 2) (x y : Alphabet) (b : Bool) :
    Block.decode p (child (joinPacket p (hs o t h) x y) b) =
      some ⟨o,Width.child t h b,7⟩ := by
  have e : child (joinPacket p (hs o t h) x y) b =
      qSlot o (t := Width.child t h b) (by simp only [Width.child]; omega) 7 := by
    change (⟨widen (packed p),1,2*(2*o.val+t.val)+b.toNat,0⟩ : Slot) =
      ⟨widen (packed p),1,4*o.val+(2+2*t.val+b.toNat-2),0⟩
    congr 1 <;> omega
  rw [e]
  exact decodeQ _ _ _

#print axioms Vectors.projectedMem
#print axioms Vectors.isSelected
#print axioms Snapshot.presentBranch
#print axioms decodeChild


end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
