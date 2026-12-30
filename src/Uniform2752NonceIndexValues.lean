import Uniform2752NonceFillPath

/-! Index retained cache labels by distinct visited ranks even when their values coincide. See NonceCount2752.md. -/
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

variable {p : P} {t : Fin 6}

def fillValues (live : Finset (Rank p t)) (fill : Rank p t → Fill) (q : Hash) (d : Fin 8) :=
  live.toList.map fun i => (fill i).label q (7-d.val)

theorem indexValues (live : Finset (Rank p t)) (fill : Rank p t → Fill) (q : Hash) (d : Fin 8) :
    ∃ index : Fin (fillValues live fill q d).length ↪ Rank p t,
      ∀ i, index i ∈ live ∧
        (fillValues live fill q d).get i = (fill (index i)).label q (7-d.val) := by
  let castIdx : Fin (fillValues live fill q d).length → Fin live.toList.length :=
    fun i => ⟨i.val,by simpa only [fillValues,List.length_map] using i.isLt⟩
  let e : Fin (fillValues live fill q d).length ↪ Rank p t :=
    ⟨fun i => live.toList.get (castIdx i),by
      intro i j eq
      have he : castIdx i = castIdx j := List.nodup_iff_injective_get.mp live.nodup_toList eq
      exact Fin.ext (congrArg Fin.val he)⟩
  refine ⟨e,fun i => ⟨Finset.mem_toList.mp (List.get_mem live.toList (castIdx i)),?_⟩⟩
  simp only [fillValues,List.get_eq_getElem,List.getElem_map]
  rfl

theorem indexDecoded (live : Finset (Rank p t)) (fill : Rank p t → Fill) (q : Hash) (d : Fin 8)
    (L : Rank p t → Alphabet)
    (value : ∀ i ∈ live, (fill i).label q (7-d.val) = wireLabel (L i)) :
    ∃ index : Fin (fillValues live fill q d).length ↪ Rank p t,
      ∀ i, (fillValues live fill q d).get i = wireLabel (L (index i)) := by
  obtain ⟨e,he⟩ := indexValues live fill q d
  exact ⟨e,fun i => (he i).2.trans (value _ (he i).1)⟩

#print axioms indexValues
#print axioms indexDecoded

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
