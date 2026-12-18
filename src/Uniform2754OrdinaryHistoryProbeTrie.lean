import Uniform2754OrdinaryHistoryProbeSeparate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B T : Type} [Fintype A] [Fintype B] {d n : ℕ}
variable (f : Ticket → Trace A B d)
def output (w : List A) (e : w.length=d) : Fin d → A :=
  fun i => w.get ⟨i.val,by omega⟩

def trie : Machine A B (List A) where
  next s a := s ++ [a]
  cost _ _ := 1
  endPrice s b := if h : s.length=d then freq f (output s h,b) else 0
  cost_pos _ _ := zero_le_one
  end_pos _ _ := by split;exact freqPos _ _;exact le_rfl

theorem trieAppend (s w : List A) (b : B) :
    (trie f).price s w b = (trie f).endPrice (s++w) b := by
  induction w generalizing s with
  | nil => rw [Machine.price,List.append_nil]
  | cons a w ih =>
    rw [Machine.price,ih]
    simp only [trie,one_mul,List.append_assoc,List.singleton_append]

theorem trieRead (x : Trace A B d) :
    read (trie f) [] x = freq f x := by
  rw [read,trieAppend,List.nil_append]
  have e : output (List.ofFn x.1) List.length_ofFn = x.1 := by
    funext i
    simp [output]
  simp only [trie,dif_pos List.length_ofFn,e]

theorem trieCost (g : Data A B d n → ℚ) :
    avg (fun a : Bucket n => g (f ∘ a)) = total (trie f) [] g := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) f g
  simp only [prod_const_one,one_mul] at e
  rw [e,total]
  apply sum_congr rfl
  intro x _
  rw [mul_comm]
  apply congrArg (fun z => g x * z)
  apply prod_congr rfl
  intro i _
  exact (trieRead f (x i)).symm

#print axioms trieCost
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
