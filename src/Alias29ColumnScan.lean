import Alias29ColumnClose
import Alias29HotRun
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
open _root_.Alias29.Images.Hot
open CellChoice.Build.KeyTail
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
abbrev Marks := Fin 108098 × Fin 108098
def target (v : Marks) : Carry :=
  fun p _ _ _ _ => if p.2.2.2.val < 256 then v.1 else v.2

def blocked (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) : Prop :=
  (read x).1.2.2 ∈ c ∨ (read x).1.2.2.2 ∈ d
instance (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :
    Decidable (blocked d c x) := by unfold blocked;infer_instance
def filterAt (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) : _root_.Alias29.Images.Hot.Filter :=
  ⟨v.1,v.2,fun r => decide (r ∈ d),fun r y => decide ((y,r) ∈ c)⟩
def probe (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :=
  check Search.bare (target v) x && !decide (blocked d c x)
theorem filter_eq (v : Marks) (d : Finset (Fin 412)) (c : Search.Cache) (x : Answer) :
    (filterAt v d c).pick x = probe v d c x := by
  unfold _root_.Alias29.Images.Hot.Filter.pick probe check blocked read
  by_cases h : good (limbs x)
  · simp only [dif_pos h,Search.anyPlace,true_and]
    generalize layout ⟨x,h⟩ = p
    simp only [_root_.Alias29.Images.Hot.Filter.eligible,_root_.Alias29.Images.Hot.Filter.target,
      filterAt,target,bne_iff_ne]
    have aux (m r : Fin 108098) (a b : Prop) [Decidable a] [Decidable b] :
        (if m ≠ r then false else if decide b then false else !decide a) =
          (decide (m = r) && !decide (a ∨ b)) := by
      by_cases e : m = r <;> by_cases l : b <;> simp [e,l]
    exact aux _ _ _ _
  · simp [h]

variable (v : Marks) {f : Failures} (h : usable f)
def liveAt (f : Failures) (x : Answer) :=
  let p := (read x).1
  p ∉ f.leaf ∧ p.2 ∉ f.branch ∧ p.2.2 ∉ f.suffix ∧ p.2.2.2 ∉ f.top

theorem wide (s : Wide.Cache) (ok : s.2 ⊆ f.suffix) (x : Answer) :
    Wide.good (Wide.data h) (target v) x ↔
      (filterAt v (f.top \ s.1) s.2).pick x ∧ liveAt f x := by
  rw [filter_eq]
  have l : (read x).1 ∈ (Wide.data h).s ↔ liveAt f x := by
    simp [Wide.data,Wide.ofFailures,Census.keep,liveAt]
  simp only [Wide.good,probe,Bool.and_eq_true,decide_eq_true_eq,l,Bool.not_eq_true',
    decide_eq_false_iff_not,blocked,Finset.mem_sdiff]
  exact ⟨fun g => ⟨⟨g.1,fun r => r.elim (fun e => g.2.2.2.1 (ok e)) (fun e => g.2.2.2.2 e.1)⟩,g.2⟩,
    fun g => ⟨g.1.1,g.2⟩⟩

theorem skip (s : Wide.Cache) (k : ℕ) (x : Answer)
    (m : (filterAt v (f.top \ s.1) s.2).pick x = false) :
    Wide.next h (target v) s k x = (s,k+1) := by
  rw [filter_eq,probe] at m
  unfold Wide.next
  dsimp only
  split
  · rfl
  next e =>
    have ne : ¬blocked (f.top \ s.1) s.2 x := e
    simp [ne] at m
    simp [Wide.miss,m]
#print axioms filter_eq
#print axioms wide
#print axioms skip
end
end Short2755.Primary.RootGame.Alias29.External.Next
