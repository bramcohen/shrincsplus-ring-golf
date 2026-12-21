import Uniform2754HighSourceProducer
import Uniform2754HighSourceCanonical

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {k : Fin 3} {i n : ℕ} {x y : Ticket}

/-- All data about the distinguished ticket that the role predicate reads. -/
def view (k : Fin 3) (x : Ticket) := (Event.path k x, Event.digits x, Event.last x)

theorem fixed_eq (h : view k x = view k y) (i : ℕ) (g : List Cover.Tile)
    (f : Fin g.length ↪ Fin n) : fixedRole k x i g f = fixedRole k y i g f := by
  obtain ⟨path,digits,last⟩ : Event.path k x = Event.path k y ∧
      Event.digits x = Event.digits y ∧ Event.last x = Event.last y := by
    simpa only [view,Prod.mk.injEq] using h
  funext b
  simp only [fixedRole,sides,suffix,Event.valid,Event.terminal,occupied,firstFrame,path,digits,last]

theorem quote_eq (h : view k x = view k y) (hi : i < 44) (g : List Cover.Tile) (n : ℕ) :
    roleQuote k x i n hi g = roleQuote k y i n hi g := by
  unfold roleQuote
  by_cases fit : g.length ≤ n
  · rw [dif_pos fit,dif_pos fit,← (roleRule k x i g hi (Fin.castLEEmb fit)).pass.total,
      ← (roleRule k y i g hi (Fin.castLEEmb fit)).pass.total,fixed_eq h]
  rw [dif_neg fit,dif_neg fit]

def charge (k : Fin 3) (e i : ℕ) (m : Fin 9) (hi : i < 44) (x : Ticket) :=
  ∑ g ∈ templates (min 11 (45-i)) (m.val+3), roleQuote k x i (e+1) hi g

def Covers (k : Fin 3) (s : Finset Ticket) :=
  ∀ x : Ticket, ∃ y ∈ s, view k x = view k y

theorem Covers.nonempty {s : Finset Ticket} (h : Covers k s) : s.Nonempty := by
  obtain ⟨y,m,_⟩ := h ((0,0),0)
  exact ⟨y,m⟩

theorem Covers.bound {s : Finset Ticket} (h : Covers k s) (e : ℕ) (m : Fin 9)
    (hi : i < 44) (x : Ticket) :
    charge k e i m hi x ≤ s.sup' h.nonempty (charge k e i m hi) := by
  obtain ⟨y,mem,eq⟩ := h x
  refine le_trans ?_ (le_sup' (charge k e i m hi) mem)
  exact le_of_eq (sum_congr rfl fun g _ => quote_eq eq hi g _)

theorem Covers.witness {s : Finset Ticket} (h : Covers k s) (e : ℕ) (m : Fin 9)
    (hi : i < 44) : ∃ y ∈ s, ∀ x, charge k e i m hi x ≤ charge k e i m hi y := by
  obtain ⟨y,mem,eq⟩ := exists_mem_eq_sup' h.nonempty (charge k e i m hi)
  exact ⟨y,mem,fun x => (h.bound e m hi x).trans_eq eq⟩

/-- Keep one representative of each observable ticket. -/
def reps {α β : Type} [Fintype α] [Nonempty α] [DecidableEq α] [DecidableEq β]
    (f : α → β) : Finset α := (univ.image f).image (Function.invFun f)

theorem reps_cover {α β : Type} [Fintype α] [Nonempty α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (x : α) : ∃ y ∈ reps f, f x = f y := by
  refine ⟨Function.invFun f (f x),?_,?_⟩
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
  · exact (Function.invFun_eq ⟨x,rfl⟩).symm

def representatives (k : Fin 3) := reps (view k)

theorem representative_cover (k : Fin 3) : Covers k (representatives k) := reps_cover (view k)

theorem contains {s : Finset Ticket} (h : Covers k s) (e : ℕ) (m : Fin 9)
    (hi : i < 44) (x : Ticket) : charge k e i m hi x ∈ s.image (charge k e i m hi) := by
  obtain ⟨y,mem,eq⟩ := h x
  exact mem_image.mpr ⟨y,mem,sum_congr rfl fun g _ => quote_eq eq.symm hi g _⟩

#print axioms Covers.witness
#print axioms representative_cover
#print axioms contains
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
