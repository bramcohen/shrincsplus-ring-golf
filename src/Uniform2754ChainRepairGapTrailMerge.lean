import Uniform2754ChainRepairGapTrailPot
import Uniform2754ChainRepairGapTrailSides
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Walk
theorem imagePrice {A B : Type} [DecidableEq A] [DecidableEq B] (T : Finset A) (f : A → B) (V : B → ℚ)
    (nn : ∀ a∈T,0 ≤ V (f a)) :
    ∑ b∈T.image f,V b ≤ ∑ a∈T,V (f a) := by
  conv_rhs => rw [←sum_fiberwise_of_maps_to (fun a h => mem_image_of_mem f h :
    ∀ a∈T,f a∈T.image f)]
  apply sum_le_sum
  intro b h
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  exact single_le_sum (fun j hj => nn j (mem_filter.mp hj).1) (mem_filter.mpr ⟨m,rfl⟩)

theorem walkNN {D : Band Tile} {g stop l r : ℤ} {U : Finset Tile}
    {p : Tile → ℚ} {V : ℤ → ℤ → ℚ} (f : Admits D U g stop p V)
    {xs : List Tile} (t : D.Trail g stop l r xs) : 0 ≤ charge p xs := by
  induction t with
  | done => simp [charge]
  | take h _ _ ih =>
    rw [charge,List.map_cons,List.prod_cons]
    exact mul_nonneg (f.positive _ (f.contains _ h.1)) ih

end Forest.Walk
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Walk
variable {i : Fin 63} {j : ℕ} {J : Type} [DecidableEq J] (F : Roster n k j i J)
variable {D o x : ℚ} {V : ℕ → ℚ}

def spanPrice (D o x : ℚ) (V : ℕ → ℚ) (z : Layout) :=
  Grouped.markers (geom F z) o * Grouped.upper (geom F z) D o x V

def SingleDay (i : Fin 63) (y : ℤ) (U : Finset Layout) (n : ℕ) :=
  (∀ z ∈ U,z.1=y) ∧
  ∀ xs ys : List Tile,
    (front y).Trail i.val y (-1) 0 xs →
    (back y (i.val+1)).Trail (i.val+1) (2048-y-(i.val+1)) (-1) 0 ys →
    xs.length+ys.length ≤ n+2 → (y,xs++ys)∈U

theorem foldAt {y : ℤ} (hy : y∈starts i) {S T : Finset Tile} {A B : ℤ → ℤ → ℚ}
    (nb : 0 ≤ base F D o x V)
    (l : Admits (front y) S i.val y (fee F D o x V y) A)
    (r : Admits (back y (i.val+1)) T (i.val+1) (2048-y-(i.val+1)) (fee F D o x V y) B) :
    ∃ U : Finset Layout,SingleDay i y U n ∧
      (∑ z∈U,spanPrice F D o x V z) ≤ base F D o x V * A (-1) 0 * B (-1) 0 := by
  obtain ⟨ly,ry⟩ := mem_Icc.mp hy
  obtain ⟨X,hx,lx⟩ := count l (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) ly
  obtain ⟨Y,hy,ry'⟩ := count r (by omega) (n+2) (l:=-1) (r:=0) (by omega) (by omega) (by omega) (by omega)
  let Z := X ×ˢ Y
  let f := fun z : List Tile × List Tile => (y,z.1++z.2)
  refine ⟨Z.image f,⟨?_,?_⟩,?_⟩
  · intro z h;obtain ⟨a,_,rfl⟩ := mem_image.mp h;rfl
  · intro a b u v w
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨(hx a).mpr ⟨u,by omega⟩,(hy b).mpr ⟨v,by omega⟩⟩,rfl⟩
  let p := fee F D o x V y
  have eq (a) (ha : a∈X) (b) (hb : b∈Y) :
      spanPrice F D o x V (f (a,b)) = base F D o x V * charge p a * charge p b := by
    have tl := ((hx a).mp ha).1
    have tr := ((hy b).mp hb).1
    rw [show (i.val:ℤ)=(i.val+1)-1 by omega] at tl
    exact (chain F D o x V y _ (clean (by omega) tl tr)).trans
      (by simp only [charge,p,List.map_append,List.prod_append,mul_assoc])
  refine (imagePrice Z f (spanPrice F D o x V) ?_).trans ?_
  · rintro ⟨a,b⟩ m
    obtain ⟨ha,hb⟩ := mem_product.mp m
    rw [eq a ha b hb]
    exact mul_nonneg (mul_nonneg nb (walkNN l ((hx a).mp ha).1)) (walkNN r ((hy b).mp hb).1)
  rw [sum_product]
  refine le_trans (sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => eq a ha b hb))).le ?_
  simp only [←mul_sum,←sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left lx nb) ry'
    (sum_nonneg fun b hb => walkNN r ((hy b).mp hb).1)
    (mul_nonneg nb (l.nonneg _ _ (by omega) (by omega) (by omega) ly))
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
