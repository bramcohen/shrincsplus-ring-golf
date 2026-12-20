import Uniform2754HighSourceOrderedEventOrdPackLookup
import Uniform2754HighSourceOrderedEventOrdPackWalk

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
variable (b : Fin 11) (i : WordIndex b) (T : Days) (t : ℕ → Bool)

def Represents (T : Days) (t : ℕ → Bool) := ∀ d : Fin 4, t d.val = true ↔ d ∈ T

theorem Represents.extend {T : Days} {t : ℕ → Bool} (h : Represents T t) (d : Fin 4) :
    Represents (insert d T) (fun j => if j = d.val then true else t j) := by
  intro j
  simp only [mem_insert,←Fin.ext_iff]
  by_cases e : j = d
  · simp [e]
  simp [e,h j]

theorem cut_eq (h : Represents T t) (d : Fin 4) :
    cut b.val i.val t d.val = threshold b i T d := by
  rw [cut,threshold,if_congr (h d) rfl rfl,wordDigits,Paths.digitAt,
    show (4*b.val+d.val)%4 = d.val by omega]
  rfl

theorem weight_eq (h : Represents T t) : weight b.val i.val t = weights b i T := by
  rw [←lookup_eq]
  unfold weight lookup
  change _root_.Alias29.FastRows.cnt b.val (cut b.val i.val t (0 : Fin 4).val)
    (cut b.val i.val t (1 : Fin 4).val) (cut b.val i.val t (2 : Fin 4).val)
    (cut b.val i.val t (3 : Fin 4).val) = _
  simp only [cut_eq b i T t h]

#print axioms weight_eq
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
