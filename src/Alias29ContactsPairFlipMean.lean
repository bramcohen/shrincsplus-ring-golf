import Alias29ContactsPairFlip
import Alias29ContactsDrawAll
import Alias29ContactsPairRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
def changes : Bits 44 × Bool ≃ Changes × Bool :=
  Equiv.ofBijective takeChanges ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨changesInj,by
      rw [Fintype.card_prod,Fintype.card_prod,bitCount]
      have t : Fintype.card Changes = 2^44 := by
        unfold Changes
        rw [Fintype.card_fun,bitCount,Fintype.card_fin]
        norm_num
      rw [t]⟩)

theorem meanChanges (f : Changes → Bool → ℚ) :
    avg (fun x : Bits 44 => avg (fun d : Bool => f (takeChanges (x,d)).1 (x 43))) =
      avg (fun c : Changes => avg (fun d : Bool => f c d)) := by
  have eq : avg (fun z : Bits 44 × Bool => f (changes z).1 (changes z).2) = avg (fun z : Changes × Bool => f z.1 z.2) := by
    rw [avgCongr changes]
    simp only [Equiv.apply_symm_apply]
  rw [avgProd,avgProd (A:=Changes)] at eq
  exact eq

theorem agrees (k : Fin 3) (z : Core k) (d : Bool) (b : Fin 11) (i : Fin 4)
    (h : 0 < 4*b.val+i.val) :
    flipWord (routeOf k z) (4*b.val) i = (takeChanges (z.2,d)).1 b i := by
  have l : 4*b.val+i.val<44 := by omega
  have m : 4*b.val+i.val-1<44 := by omega
  simp only [flipWord,routeOf,takeChanges,dif_pos l,dif_pos h,dif_pos m]

#print axioms meanChanges
#print axioms agrees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
