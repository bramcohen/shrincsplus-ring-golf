import Uniform2754HighSourceOrderedEventOrdEarlyForest
import Uniform2754HighSourceOrderedEventOrdEarlyInject

/-! Enumerate the retained rows once, independently of any witness.
The three bits at a row are read from the address of its node and
the addresses of its two children. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure Ref where
  arm : ℕ
  path : List Bool
  t : ℕ
  parent : Site
  child : Site

namespace Ref

def read (zs : List Shape) (a : Ref) : Row :=
  ⟨a.t,a.parent,a.child,Arm.readBit zs a.arm a.path,
    Arm.readBit zs a.arm (a.path ++ [false]),Arm.readBit zs a.arm (a.path ++ [true])⟩

variable (R : ℕ → Slice) (W : Finset Pin)

def tree (i : ℕ) : ℕ → ℕ → Site → Site → List Bool → List Ref
  | 0, _, _, _, _ => []
  | n+1, t, x, c, p =>
    if retained R W (n+1) t c then
      ⟨i,p,t,x,c⟩ ::
        (tree i n (t+1) c (step c false) (p ++ [false]) ++
         tree i n (t+1) c (step c true) (p ++ [true]))
    else []

def refs : ℕ → List Arm → List Ref
  | _, [] => []
  | i, a::l => tree R W i a.depth a.departure a.parent a.child [] ++ refs (i+1) l

theorem read_tree (zs : List Shape) (i n t : ℕ) (x c : Site) (p : List Bool)
    (z : Shape) (hr : ∀ q, Arm.readBit zs i (p ++ q) = z.active q) :
    (tree R W i n t x c p).map (read zs) = Row.rows R W n t x c z := by
  induction n generalizing t x c p z with
  | zero => rfl
  | succ n ih =>
    rw [tree,Row.rows]
    split
    · have hc (d : Bool) (q : List Bool) :
          Arm.readBit zs i (p ++ [d] ++ q) = (Row.sub z d).active q := by
        rw [List.append_assoc,hr]
        cases z <;> cases d <;> rfl
      have h0 : Arm.readBit zs i p = z.active [] := by simpa using hr []
      rw [List.map_cons,List.map_append,ih _ _ _ _ _ (hc false),ih _ _ _ _ _ (hc true)]
      simp only [read,h0,hr]
    rfl

theorem read_refs (zs : List Shape) (i : ℕ) {l : List Arm} {ys : List Shape}
    (hm : ys ∈ Arm.routes l) (hr : ∀ j, zs[i+j]? = ys[j]?) :
    (refs R W i l).map (read zs) = Arm.forest R W l ys := by
  induction l generalizing i ys with
  | nil => simp [refs,Arm.forest]
  | cons a l ih =>
    obtain ⟨⟨z,ys⟩,hz,rfl⟩ := mem_map.mp hm
    have hy := (mem_product.mp hz).2
    have h0 : zs[i]? = some z := hr 0
    have ht (j : ℕ) : zs[i+1+j]? = ys[j]? := by
      rw [show i+1+j = i+(j+1) by omega]
      exact hr (j+1)
    change _ = Arm.forest R W (a::l) (z::ys)
    rw [refs,Arm.forest,List.map_append,ih (i+1) hy ht]
    exact congrArg (fun xs => xs ++ Arm.forest R W l ys)
      (read_tree R W zs i _ _ _ _ [] z (by intro q; simp [Arm.readBit,h0]))

theorem forest_eq {l : List Arm} {zs : List Shape} (hz : zs ∈ Arm.routes l) :
    Arm.forest R W l zs = (refs R W 0 l).map (read zs) :=
  (read_refs R W zs 0 hz (by simp)).symm

#print axioms forest_eq
end Ref
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
