import Uniform2754ChainRepairScript
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {q z g a : ℕ} {d : Fin 4} {t : Wide.Ticket} {ts : List Wide.Ticket}
    {T : Template} {ds : List (Fin 4)}

def alternates (d : Fin 4) (p : Fin 9 × Bool) : Wide.Ticket :=
  ⟨d,p.1.val,Wide.Repair.width (if p.2 then p.1.val else p.1.val-1),by omega⟩

def alphabet (d : Fin 4) := univ.image (alternates d)

theorem allLetters (h : Wide.Repair.legal s d t) : t∈alphabet d := by
  unfold alphabet
  rcases t with ⟨i,j,n,e⟩
  have eq : i=d := h.1
  subst i
  have u : (options 8 j n).Nonempty := h.2.2.1
  rcases Wide.Repair.classify e u with rfl|⟨_,rfl⟩
  · exact mem_image.mpr ⟨(⟨j,by omega⟩,true),mem_univ _,rfl⟩
  exact mem_image.mpr ⟨(⟨j,by omega⟩,false),mem_univ _,rfl⟩

attribute [local irreducible] alphabet

def lines (s : ℕ) (d : Fin 4) (g : ℕ) :=
  (insert ([] : List Wide.Ticket)
    (((alphabet d).image fun t => [t]) ∪
      ((alphabet d ×ˢ alphabet d).image fun x => [x.1,x.2]))).filter (permitted s d g)

theorem selectLine (e : permitted s d g ts) : ts∈lines s d g := by
  unfold lines
  refine mem_filter.mpr ⟨?_,e⟩
  rcases e with f|⟨_,t,rfl,h,_⟩
  · cases ts with
    | nil => exact mem_insert_self ..
    | cons x ys =>
      rw [fitsRow] at f
      have u := allLetters f.2.1
      apply mem_insert_of_mem
      cases ys with
      | nil => exact mem_union_left _ (mem_image.mpr ⟨x,u,rfl⟩)
      | cons y zs =>
        have k := f.2.2.2
        rw [fitsRow] at k
        have v := allLetters k.2.1
        cases zs with
        | nil => exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨u,v⟩,rfl⟩)
        | cons => exact (show False from k.2.2.2).elim
  exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,allLetters h,rfl⟩))

attribute [local irreducible] lines

def scripts (s q z : ℕ) : List (Fin 4) → ℕ → Finset Template
  | [],_ => {[]}
  | d::ds,a => (lines s d (Wide.Repair.quota s q z d a)).biUnion fun x =>
    (scripts s q z ds (a+x.length)).image (List.cons x)

theorem scriptMem (e : script s q z ds a T) : T∈scripts s q z ds a := by
  induction ds generalizing T a with
  | nil =>
    cases T with
    | nil => rw [scripts];exact mem_singleton_self _
    | cons => simp only [script] at e
  | cons d ds ih =>
    cases T with
    | nil => simp only [script] at e
    | cons x T =>
      rw [script] at e
      rw [scripts]
      exact mem_biUnion.mpr ⟨x,selectLine e.1,mem_image_of_mem _ (ih e.2)⟩

theorem scriptSum (s q z : ℕ) (d : Fin 4) (ds : List (Fin 4)) (a : ℕ) (f : Template → ℚ) :
    (∑ T∈scripts s q z (d::ds) a,f T) =
      ∑ x∈lines s d (Wide.Repair.quota s q z d a),∑ R∈scripts s q z ds (a+x.length),f (x::R) := by
  rw [scripts]
  rw [sum_biUnion]
  · refine sum_congr rfl fun x _ => sum_image ?_
    exact fun i _ j _ e => (List.cons.inj e).2
  intro i _ j _ h
  apply disjoint_left.mpr
  intro T y z
  obtain ⟨v,_,rfl⟩ := mem_image.mp y
  obtain ⟨w,_,e⟩ := mem_image.mp z
  exact h (List.cons.inj e).1.symm
#print axioms scriptSum
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

