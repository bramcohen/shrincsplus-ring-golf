import Uniform2754OrderedClosedSparse
import Uniform2754ChainOrderedProofNative
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Paired.Forest Finset
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {k : Fin 3} {A T : Finset (Core k)} {d i j lag m : ℕ} {w : Path} {M : ℚ}

theorem pendingCard (hw : (w.site 0).val < Event.width k)
    (e : Slice k A w i M .pending) :
    (Event.width k - 1)*2^44 ≤ A.card := by
  let y : Fin (Event.width k) := ⟨(w.site 0).val,hw⟩
  have sub : (univ.erase y ×ˢ (univ : Finset (Bits 44))) ⊆ A := by
    intro v hv
    apply (e.virgin rfl v).mpr
    intro same
    apply (mem_erase.mp (mem_product.mp hv).1).1
    have eq := congrArg Fin.val same
    exact Fin.ext eq
  have z := card_le_card sub
  rw [card_product,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,card_univ,
    bitCount] at z
  exact z

theorem pendingHistory (hw : (w.site 0).val < Event.width k)
    (e : Slice k A w i M .pending) :
    Paired.History (routeOf k) Prod.fst w A 0 M .pending := by
  have nz : 0 < Event.width k - 1 := by fin_cases k <;> decide +kernel
  refine ⟨fun x hx => iff_of_false ((e.virgin rfl x).mp hx) (by decide),?_,
    fun x hx => ⟨(e.virgin rfl x).mp hx,rfl⟩⟩
  apply sparseMono (routeOf k) (injectionSparse _ (fun x _ y _ => (canonical k).2 x y))
    (Subset.refl _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (by exact_mod_cast pendingCard hw e : ((Event.width k - 1:ℕ):ℚ)*2^44 ≤ A.card) e.mass
#print axioms pendingHistory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
