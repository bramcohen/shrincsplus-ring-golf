import Uniform2752LargeFirstJoint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace Refresh

variable {B L : Type} {I X : B → Type}

abbrev Pool (L : Type) (X : B → Type) := L → (b : B) → X b
abbrev Slice (I X : B → Type) := (b : B) → I b → X b

def select (g : ∀ b, I b → L) (a : Pool L X) : Slice I X :=
  fun b i => a (g b i) b

def insertAt (g : ∀ b, I b → L) (a : Pool L X) (v : Slice I X) : Pool L X :=
  fun l b => @dite (X b) (∃ i, g b i = l) (Classical.propDecidable _)
    (fun h => v b h.choose) (fun _ => a l b)

theorem read_insert (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (a : Pool L X) (v : Slice I X) : select g (insertAt g a v) = v := by
  funext b i
  have h : ∃ j, g b j = g b i := ⟨i,rfl⟩
  rw [select,insertAt,dif_pos h,inj b h.choose_spec]

def swap (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b)) :
    (Pool L X × Slice I X) ≃ (Pool L X × Slice I X) :=
  let s : (Pool L X × Slice I X) → (Pool L X × Slice I X) :=
    fun x => (insertAt g x.1 x.2,select g x.1)
  have h : Function.Involutive s := by
    rintro ⟨a,v⟩
    apply Prod.ext
    · funext l b
      change insertAt g (insertAt g a v) (select g a) l b = a l b
      unfold insertAt
      let : Decidable (∃ i, g b i = l) := Classical.propDecidable _
      split
      · next e => exact congrArg (fun x => a x b) e.choose_spec
      · rfl
    · exact read_insert g inj a v
  ⟨s,s,h,h⟩

variable [DecidableEq B] [DecidableEq L] [∀ b, DecidableEq (I b)] [Fintype B] [Fintype L] [∀ b, Fintype (I b)] [∀ b, Fintype (X b)]

theorem exchange (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (F : Pool L X → Slice I X → ℚ)
    (stable : ∀ a v w, F (insertAt g a v) w = F a w) :
    (∑ a, F a (select g a)) * (Fintype.card (Slice I X) : ℚ) =
      ∑ a, ∑ w, F a w := by
  have eq := Equiv.sum_comp (swap (X := X) g inj)
    (fun x => F x.1 x.2)
  simp only [Fintype.sum_prod_type,swap,Equiv.coe_fn_mk,stable,sum_const,nsmul_eq_mul,
    ← mul_sum] at eq
  rw [mul_comm]
  exact eq

end Refresh

namespace Refresh

variable {B L : Type} {I X : B → Type}
  [DecidableEq B] [DecidableEq L] [∀ b, DecidableEq (I b)] [Fintype B] [Fintype L] [∀ b, Fintype (I b)] [∀ b, Fintype (X b)]

theorem uniform (g : ∀ b, I b → L) (inj : ∀ b, Function.Injective (g b))
    (F : Slice I X → ℚ) :
    (∑ a, F (select g a)) * (Fintype.card (Slice I X) : ℚ) =
      (Fintype.card (Pool L X) : ℚ) * ∑ w, F w := by
  have h := exchange g inj (fun _ w => F w) (fun _ _ _ => rfl)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using h

abbrev Group (S : B → Finset L) (b : B) := Option ↥(S b)
def label (S : B → Finset L) (b : B) (i : Group S b) := i.map Subtype.val

omit [DecidableEq B] [DecidableEq L] [Fintype B] [Fintype L] in
theorem distinct (S : B → Finset L) (b : B) : Function.Injective (label S b) := by
  rintro (_|x) (_|y) h <;> simp [label] at h ⊢
  exact h

omit [Fintype L] in
theorem size (S : B → Finset L) (X : B → Type) [∀ b, Fintype (X b)] :
    Fintype.card (Slice (Group S) X) = ∏ b, Fintype.card (X b) ^ ((S b).card + 1) := by
  rw [Fintype.card_pi]
  simp only [Group,Fintype.card_fun,Fintype.card_option,Fintype.card_coe]

theorem grouped (S : B → Finset L) (F : Slice (Group S) X → ℚ) :
    (∑ a, F (select (label S) a)) *
      ((∏ b, Fintype.card (X b) ^ ((S b).card + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option L) X) : ℚ) * ∑ w, F w := by
  rw [← size S X]
  exact uniform (label S) (distinct S) F

end Refresh

namespace Refresh
open Contacts Paths Batch Ordering MiddleBand
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def participants (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11) :=
  carrier (SweepMatrix.active k a r z)

theorem participant_count (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11) :
    (participants k a r z).card =
      incoming (MiddleBand.physical k q) a r z + arrivals11 (MiddleBand.physical k q) a r z := by
  have dis := separate (SweepMatrix.active k a r z) (central_run
    (fun l => Event.path k (a l)) (Event.path k r) (4*z.val))
  rw [participants,carrier,card_union_of_disjoint dis,incoming_eq,arrivals11_eq]
  rfl

abbrev Ranks (z : Fin 11) := Fin (Paths.radix z.val)

theorem rank_average (k : Fin 3) (a : Bucket q) (r : Ticket)
    (F : Slice (Group (participants k a r)) Ranks → ℚ) :
    (∑ v, F (select (label (participants k a r)) v)) *
      ((∏ z : Fin 11, Paths.radix z.val ^ (incoming (MiddleBand.physical k q) a r z +
        arrivals11 (MiddleBand.physical k q) a r z + 1) : ℕ) : ℚ) =
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) * ∑ w, F w := by
  simpa only [Ranks,Fintype.card_fin,participant_count] using grouped (participants k a r) F

end Refresh

#print axioms Refresh.exchange
#print axioms Refresh.grouped
#print axioms Refresh.rank_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
