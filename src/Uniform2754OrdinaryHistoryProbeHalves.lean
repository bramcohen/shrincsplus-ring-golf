import Uniform2754OrdinaryHistoryProbeHist
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
variable {X Y H : Type} {n : ℕ}
def heard (D : X → Claims) (x : Fin n → X) : Claims := fun q => ∃ i,D (x i) q

theorem sameHeard (D : X → Claims) (x : Fin n → X) (e : Equiv.Perm (Fin n)) :
    heard D (x ∘ e) = heard D x := by
  funext q
  exact propext ⟨fun ⟨i,p⟩ => ⟨e i,p⟩,
    fun ⟨i,p⟩ => ⟨e.symm i,by simpa using p⟩⟩

def before (d : ℕ) (D : X → Claims) (x : Fin n → X) :=
  Masks.ind (∀ i<d,∀ b,heard D x (.early i b))
def after (d j : ℕ) (D : Y → Claims) (x : Fin n → Y) :=
  let m := heard D x
  Masks.ind (¬(∀ b,m (.early j b)) ∧
    (∀ i,d ≤ i → i<j → ∀ b,m (.early i b)) ∧
    (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
    ∀ i,m (.last i))

variable (d j : ℕ) (D : X → Claims) (E : Y → Claims)

theorem beforeSym : Symmetric (n:=n) (before d D) := by
  intro x e
  simp only [before,sameHeard]
theorem afterSym : Symmetric (n:=n) (after d j E) := by
  intro x e
  simp only [after,sameHeard]

theorem positive (z : Fin n → X × Y) :
    0 ≤ joined (before d D) (after d j E) z := by
  simp only [joined,before,after,Masks.ind]
  split_ifs <;> norm_num

variable (k : Fin 3) (r : Ticket) (encode : Ticket → X × Y)
def faithful :=
  (∀ a i,i<d → ∀ b,D (encode a).1 (.early i b) ↔ probe k j r a (.early i b)) ∧
  (∀ a i,d ≤ i → i ≤ j → ∀ b,E (encode a).2 (.early i b) ↔ probe k j r a (.early i b)) ∧
  (∀ a i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i →
    (E (encode a).2 (.later i ys) ↔ probe k j r a (.later i ys))) ∧
  (∀ a i,E (encode a).2 (.last i) ↔ probe k j r a (.last i))

theorem passed (hd : d ≤ j) (rep : faithful d j D E k r encode)
    (x : Bucket n) (h : deepAt j k n x r) :
    1 ≤ joined (before d D) (after d j E) (encode ∘ x) := by
  obtain ⟨_,miss,old,late,last⟩ := (admittedDeep k j r x).mpr h
  have p : ∀ i<d,∀ b,heard D (fun h => (encode (x h)).1) (.early i b) := by
    intro i e b
    obtain ⟨z,m⟩ := old i (by omega) b
    exact ⟨z,(rep.1 _ _ e _).mpr m⟩
  simp only [joined,before,after,Function.comp_apply,show
    Masks.ind (∀ i<d,∀ b,heard D (fun h => (encode (x h)).1) (.early i b))=1 from if_pos p,one_mul]
  unfold Masks.ind
  refine le_of_eq (if_pos ?_).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    apply miss
    intro b
    obtain ⟨i,m⟩ := e b
    exact ⟨i,(rep.2.1 _ _ hd le_rfl b).mp m⟩
  · intro i u v b
    obtain ⟨z,m⟩ := old i v b
    exact ⟨z,(rep.2.1 _ _ u v.le b).mpr m⟩
  · intro i u v ys w
    obtain ⟨z,m⟩ := late i u v ys w
    exact ⟨z,(rep.2.2.1 _ _ u v _ w).mpr m⟩
  intro i
  obtain ⟨z,m⟩ := last i
  exact ⟨z,(rep.2.2.2 _ i).mpr m⟩

#print axioms passed
end Middle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
