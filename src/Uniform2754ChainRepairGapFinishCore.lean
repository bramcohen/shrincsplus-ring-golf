import Uniform2754ChainRepairGapPatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {u v : ℕ}
def finishCore (u v : ℕ) (z x : Core k) :=
  patchCore u x (patchCore v z x)

theorem finishPrefix (z x : Core k) :
    Prefix u (routeOf k x) (routeOf k (finishCore u v z x)) := patchPrefix .. 

theorem finishJoin (z x : Core k) (eq : (routeOf k x).site u=(routeOf k z).site u)
    (i : ℕ) (l : u ≤ i) (e : i<v) :
    (routeOf k (finishCore u v z x)).site i=(routeOf k z).site i ∧
    (routeOf k (finishCore u v z x)).dir i=(routeOf k z).dir i := by
  have d (t) (a : u ≤ t) (b : t<v) :
      (routeOf k (finishCore u v z x)).dir t=(routeOf k z).dir t := by
    simp [finishCore,routeOf,patchCore,not_lt.mpr a,b]
  refine ⟨?_,d i l e⟩
  induction i, l using Nat.le_induction with
  | base => exact ((finishPrefix (u:=u) (v:=v) z x).1 u le_rfl).symm.trans eq
  | succ i l ih => rw [Path.follows,Path.follows,ih (by omega),d i l (by omega)]

def tailBits (u v : ℕ) (x : Core k) : Bits (v-u) :=
  fun i => (routeOf k x).dir (u+i.val)

theorem tailCapture (z : Core k) (T : Finset (Core k)) :
    T.card  ≤  ((T.image (finishCore u v z)).card * 2^(v-u)) := by
  let f := fun x : Core k => (finishCore u v z x,tailBits u v x)
  rw [←bitCount (v-u),←card_univ,←card_product]
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  intro x _ y _ h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  have fst := congrArg Prod.fst a
  refine Prod.ext fst ?_
  funext i
  by_cases m : u ≤ i.val ∧ i.val<v
  · have e := congrFun b ⟨i.val-u,by omega⟩
    simpa only [f,tailBits,Nat.add_sub_of_le m.1,routeOf,dif_pos i.isLt] using e
  have g := congrFun (congrArg Prod.snd a) i
  simp only [f,finishCore,patchCore] at g
  split_ifs at g <;> first | exact g | omega
#print axioms tailCapture
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
