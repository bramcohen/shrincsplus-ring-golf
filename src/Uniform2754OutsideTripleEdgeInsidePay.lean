import Uniform2754OutsideTripleEdgeInside
import Uniform2754OutsideTripleEdgeSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

def selectedHit (k : Fin 3) (x : Ticket) (i h : ℕ) (ys : List (Mark (Fin n))) (b : Bucket n) :=
  (∃ xs, realization k x i h b xs ∧ ys ⊆ xs ∧ 11 ≤ xs.length) ∧ shape k (Event.path k x) i ys b

def hitRoute (k : Fin 3) (x : Ticket) (i h d : ℕ) (H : Fin n → Ticket → Prop)
    (g : List Tile) (b : Bucket n) :=
  history H b ∧ ∃ ys, selectedHit k x i h ys b ∧ ys.map forget=g ∧ ys.length=d ∧ (ys.map Mark.key).Nodup

theorem hitPrice (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    (g : List Tile) (d : ℕ) :
    probability (hitRoute k x i h d H g) ≤ probability (history H) * 2 *
      orderedCost univ v.fee d := by
  let B := fun S (σ : Equiv.Perm (Fin d)) (b : Bucket n) => history H b ∧
    ∃ ys, selectedHit k x i h ys b ∧ ys.map forget=g ∧ owners ys=S ∧ Uniform2754.HighSource.keys S σ=ys.map Mark.key
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,ys,m,q,e,u⟩
    have o : owners ys = (ys.map Mark.key).toFinset := by ext; simp [owners]
    have c : (owners ys).card=(ys.map Mark.key).length := by rw [o,List.toFinset_card_of_nodup u]
    have len : d=(ys.map Mark.key).length := by rw [List.length_map,e]
    obtain ⟨σ,j⟩ := encodeKeys _ _ len (by intro t;rw [o];simp) c
    exact ⟨_,mem_powersetCard.mpr ⟨subset_univ _,c.trans len.symm⟩,σ,a,ys,m,q,rfl,j⟩
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,hb,ys,⟨⟨xs,e,sub,len⟩,_⟩,q,r,w⟩ := t
    have u := selected v hh last e hb sub len
    rw [r] at u
    refine le_trans ?_ u
    apply probMono
    rintro b ⟨a,zs,z,q',_,w'⟩
    have eq := uniqueMarks (q.trans q'.symm) (w.symm.trans w')
    rw [eq]
    exact ⟨a,z.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg (probNN _) (by positivity)) (prod_nonneg (fun a _ => v.nn a))

def inner (d : ℕ) (g : List Tile) := (g.drop 1).take d

theorem intoRoute {xs : List (Mark (Fin n))} {b : Bucket n} {d : ℕ}
    (e : realization k x i h b xs) (sh : shape k (Event.path k x) i xs b)
    (hi : history H b) (hh : h ≤ 11) (u : 11 ≤ xs.length) (z : d+2 ≤ xs.length) :
    hitRoute k x i h d H (inner d (xs.map forget)) b := by
  cases xs with
  | nil => simp at u
  | cons a xs =>
    have s : ∃ f zs, xs.drop d = f::zs := by
      have q : (xs.drop d).length > 0 := by simp at z ⊢; omega
      cases m : xs.drop d with
      | nil => simp [m] at q
      | cons f zs => exact ⟨_,_,rfl⟩
    obtain ⟨f,zs,q⟩ := s
    have m : a::(xs.take d ++ f :: zs) = a::xs := by rw [←q,List.take_append_drop]
    have distinct := insideDistinct (ys:=xs.take d) (a:=a) (z:=f) (zs:=zs)
      (show Complete (firstFrame k x i) (Event.tapes k b) (i+1) h _ from by rw [m];exact e) hh
    have sub : xs.take d ⊆ a::xs := fun t ht => List.mem_cons_of_mem _ (List.mem_of_mem_take ht)
    refine ⟨hi,xs.take d,⟨⟨_,e,sub,u⟩,fun t ht => sh t (sub ht)⟩,?_,?_,distinct⟩
    · simp [inner,List.map_take]
    · rw [List.length_take,min_eq_left (by simp at z;omega)]

#print axioms hitPrice
#print axioms intoRoute
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
