import Uniform2754TransportWitness
import Uniform2754TransportQueueSiteWire
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)

def depth : K × Coord → ℕ
  | (_, .inl (_,_,d)) => 7-d.val
  | (_, .inr (_,d)) => 14-d.val

theorem earlier (base : ∀ x y, u.base x = u.base y)
    (x y : K × Coord → Label) (j : K × Coord)
    (h : ∀ l, depth l < depth j → x l = y l) :
    (w.build a u).cell x (w.addr a j) = (w.build a u).cell y (w.addr a j) := by
  apply Fin.ext
  change (w.build a u).keys x (w.addr a j) = (w.build a u).keys y (w.addr a j)
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · simp only [addr,chosen]
    split
    · rename_i hd
      have e := h (k,.inl (b,c,⟨d.val+1,by omega⟩)) (by simp only [depth]; omega)
      have f := w.fields_eq a u.fallback (.q k b c ⟨d.val,hd⟩)
      simp only [field,src] at f
      simp only [Prefix.keys,build,read,packet,f,quarter,value,e]
      rfl
    · simp only [Prefix.keys,build,read,packet,base x y]
  · simp only [addr,chosen]
    split
    · rename_i hd
      have e := h (k,.inr (b,⟨d.val+1,hd⟩)) (by simp only [depth]; omega)
      have f := w.fields_eq a u.fallback (.h k b ⟨d.val+1,hd⟩)
      simp only [field,src] at f
      simp only [Prefix.keys,build,read,packet,f,half,value,e]
      rfl
    · have e (c : Bool) := h (k,.inl (b,c,0)) (by simp only [depth,Fin.val_zero]; omega)
      have f (c : Bool) := w.fields_eq a u.fallback (.pair k b c)
      simp only [field,src] at f
      simp only [Prefix.keys,build,read,packet,f,quarter,value,e]
      rfl

variable [Fintype K] [DecidableEq K]
variable (anchor : K × Coord → Label)
  (good : anchor ∈ box (w.build a u).excluded)
  (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace anchor).2)
include good covers in
def slice : Slice (K × Coord) Half S where
  t := w.build a u
  anchor := anchor
  good := good
  table x := (w.build a u).realize x (w.tag a u.fixed)
  hidden := w.hidden a
  tag := w.tag a u.fixed
  fixed := (w.ordinary a ((w.build a u).trace anchor).2).map u.fixed
  layout := w.layout a u.fixed _ (List.Nodup.of_map _ (once _ _ _ _ _ _ (by simp))) covers
  matchAt x hx i hi := (w.build a u).realizes x _ i (by
    unfold Prefix.entries
    rwa [(w.build a u).identical hx good])
  visibleAt x _ i _ := w.visibleAt a u x i

theorem distinct (base : ∀ x y, u.base x = u.base y)
    {x y : K × Coord → Label} (ne : x ≠ y) :
    (w.slice a u anchor good covers).conflict x (w.slice a u anchor good covers) y := by
  by_contra no
  apply ne
  funext j
  suffices h : ∀ n : ℕ, ∀ l : K × Coord, depth l < n → x l = y l from h _ j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    have eq := w.earlier a u base x y l (fun k hk => ih k (by omega))
    by_contra diff
    apply no
    refine ⟨w.addr a l,covers l,w.addr a l,covers l,eq,?_⟩
    change evalTag x (w.tag a u.fixed (w.addr a l)) ≠ evalTag y (w.tag a u.fixed (w.addr a l))
    rw [w.marked]
    exact diff

#print axioms distinct
#print axioms earlier
end
end Uniform2754.Menu.Transport.QueueSite.Layout
