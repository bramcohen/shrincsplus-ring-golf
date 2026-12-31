import Alias29CoverTrail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band
open Finset
open scoped Classical
set_option maxHeartbeats 1900000
variable {α : Type} (D : Band α)
def vacant (z : ℤ) := ¬∃ x, D.allowed x ∧ D.left x ≤ z ∧ z < D.right x
def hole (N y g : ℤ) := 0≤y ∧ 0<g ∧ y+g≤N ∧ ∀ z, y≤z → z < y+g → D.vacant z
structure Widest (N y g : ℤ) : Prop where
  gap : D.hole N y g
  limit : ∀ u m, D.hole N u m → m ≤ g
  first : ∀ u, D.hole N u g → y ≤ u
theorem chooseGap {N : ℤ} (h : ∃ z, 0≤z ∧ z < N ∧ D.vacant z) : ∃ y g, D.Widest N y g := by
  obtain ⟨z,a,b,c⟩ := h
  have t : D.hole N z 1 := ⟨a,by decide,by omega,fun x l r => by rwa [show x=z by omega]⟩
  let sizes := (Icc 1 N).filter fun g => ∃ y, D.hole N y g
  have ne : sizes.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,z,t⟩⟩
  let g := sizes.max' ne
  obtain ⟨w,hw⟩ := (mem_filter.mp (sizes.max'_mem ne)).2
  let starts := (Icc 0 N).filter fun y => D.hole N y g
  have e (y : ℤ) (hy : D.hole N y g) : y ∈ starts := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy.1,by have := hy.2.1;have := hy.2.2.1;omega⟩,hy⟩
  have ew : starts.Nonempty := ⟨w,e w hw⟩
  refine ⟨starts.min' ew,g,(mem_filter.mp (starts.min'_mem ew)).2,?_,fun u hu => min'_le starts _ (e u hu)⟩
  intro u m hm
  refine le_max' sizes _ (mem_filter.mpr ⟨mem_Icc.mpr ?_,u,hm⟩)
  unfold hole at hm
  omega
def side (y : ℤ) : Band α := ⟨D.left,D.right,fun a => D.allowed a ∧ D.right a≤y⟩
def flip (N : ℤ) : Band α := ⟨fun a => N-D.right a,fun a => N-D.left a,D.allowed⟩
theorem flipHole {N y g : ℤ} (h : (D.flip N).hole N y g) : D.hole N (N-y-g) g := by
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨by omega,b,by omega,?_⟩
  rintro z l r ⟨x,u,v,w⟩
  exact e (N-1-z) (by omega) (by omega) ⟨x,u,by change N-D.right x ≤ _;omega,by change _ < N-D.left x;omega⟩
theorem sideExists {N y g m : ℤ} (base : ∀ x, D.allowed x → 0≤D.left x) (h : D.hole N y g)
    (hm : 0 < m) (mg : m≤g+1) (maximal : ∀ u, u < y → ¬D.hole N u m) :
    ∃ xs, (D.side y).Trail (m-1) y (-1) 0 xs := by
  obtain ⟨a,b,c,e⟩ := h
  apply greedy (start:=0)
  · intro r l u
    by_contra ne
    have t : r+m≤N := by omega
    apply maximal r u
    refine ⟨l,hm,t,?_⟩
    rintro z j k ⟨x,w,v,d⟩
    have zy : z < y := lt_of_not_ge fun t => e z t (by omega) ⟨x,w,v,d⟩
    have high : D.right x≤y := by
      by_contra no
      exact e y le_rfl (by omega) ⟨x,w,by omega,by omega⟩
    exact ne ⟨x,⟨w,high⟩,by change D.left x ≤ _;omega,by change _ < D.right x;omega⟩
  · exact fun _ hx => hx.2
  · exact le_rfl
  · exact a
  intro x hx hleft
  have := base x hx.1
  change D.left x ≤ -1 at hleft
  omega
theorem bothSides {N y g : ℤ} (base : ∀ x, D.allowed x → 0≤D.left x ∧ D.right x≤N)
    (h : D.Widest N y g) :
    (∃ xs, (D.side y).Trail (g-1) y (-1) 0 xs) ∧
    (∃ xs, ((D.flip N).side (N-y-g)).Trail g (N-y-g) (-1) 0 xs) := by
  obtain ⟨a,b,c,e⟩ := h.gap
  constructor
  · exact sideExists D (fun x u => (base x u).1) h.gap b (by omega)
      (fun u hu t => (not_lt.mpr (h.first u t)) hu)
  have rev : (D.flip N).hole N (N-y-g) g := by
    refine ⟨by omega,b,by omega,?_⟩
    rintro z j k ⟨x,w,v,d⟩
    change N-D.right x ≤ z at v
    change z < N-D.left x at d
    exact e (N-1-z) (by omega) (by omega) ⟨x,w,by omega,by omega⟩
  have z := sideExists (D.flip N) (fun x u => sub_nonneg.mpr (base x u).2) rev
    (m:=g+1) (by omega) le_rfl (fun u _ t => by have := h.limit _ _ (flipHole D t);omega)
  simpa using z
#print axioms bothSides
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Band

-- rss41003
