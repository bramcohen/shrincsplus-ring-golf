import Alias29ContactsBits
import Alias29ContactsDrawAll
import Alias29ContactsPairRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
section
abbrev Changes := Fin 11 → Bits 4
def takeChanges (x : Bits 44 × Bool) : Changes × Bool :=
  (fun b i =>
    let t := 4*b.val+i.val
    if e : 0<t then (x.1 ⟨t-1,by unfold t;omega⟩ != x.1 ⟨t,by unfold t;omega⟩)
    else x.2,x.1 43)

theorem changesInj : Function.Injective takeChanges := by
  intro x y h
  have d := congrArg Prod.snd h
  change x.1 43=y.1 43 at d
  have step (t : ℕ) (ht : t < 44) (l : 0<t) :
      (x.1 ⟨t-1,by omega⟩ != x.1 ⟨t,ht⟩) = (y.1 ⟨t-1,by omega⟩ != y.1 ⟨t,ht⟩) := by
    let b : Fin 11 := ⟨t/4,by omega⟩
    let i : Fin 4 := ⟨t%4,by omega⟩
    have k : 4*b.val+i.val=t := by simp [b,i];omega
    have v := congrFun (congrFun (congrArg Prod.fst h) b) i
    simp only [takeChanges,k,dif_pos l] at v
    exact v
  have a (n : ℕ) (hn : n≤43) :
      x.1 ⟨43-n,by omega⟩ = y.1 ⟨43-n,by omega⟩ := by
    induction n with
    | zero => exact d
    | succ n ih =>
      have v := step (43-n) (by omega) (by omega)
      simp only [ih (by omega),show 43-n-1=43-(n+1) by omega] at v
      generalize y.1 ⟨43-n,by omega⟩ = z at v
      cases z <;> simpa using v
  refine Prod.ext ?_ ?_
  · funext i
    simpa only [Nat.sub_sub_self (show i.val≤43 by omega)] using a (43-i.val) (by omega)
  exact congrFun (congrFun (congrArg Prod.fst h) 0) 0

#print axioms changesInj
end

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
