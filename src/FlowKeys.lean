import FlowLocal
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

-- Both layers of compression are exact before integer rounding.
structure Middle where
  k : ℕ
  r : ℕ
  x : ℕ
  y : ℕ
  h : ℕ
  deriving DecidableEq

def mid (q t : ℕ) (a : State) (r : ℕ) : Middle :=
  if t=13 then ⟨a.k,r,0,0,0⟩ else
    ⟨a.k,r,a.x,a.y,min a.z (q-a.k-r-a.x-a.y)⟩
def advance (t : ℕ) (m : Middle) (i : ℕ) : State :=
  if t=13 then initialState i else ⟨i,m.k+m.r-i,m.x,m.y,m.h⟩

theorem kMid (q t : ℕ) (a : State) (r : ℕ) : (mid q t a r).k=a.k := by
  unfold mid; split <;> rfl
theorem rMid (q t : ℕ) (a : State) (r : ℕ) : (mid q t a r).r=r := by
  unfold mid; split <;> rfl

theorem splitChoices (q t : ℕ) (a : State) (v : Step → ℚ) :
    (∑ u ∈ choices q t a, v u) =
      ∑ r ∈ activeRows q t a, ∑ i ∈ range (a.k+r+1), v ⟨a,r,i⟩ := by
  symm
  rw [sum_sigma' (σ:=fun _ : ℕ => ℕ)]
  apply sum_bij (fun p _ => Step.mk a p.1 p.2)
  · rintro ⟨r,i⟩ h
    obtain ⟨hr,hi⟩ := mem_sigma.mp h
    obtain ⟨e,_,y⟩ := (mem_filter.mp hr).2
    exact isChoice q t ⟨a,r,i⟩ ⟨e,Nat.le_of_lt_succ (mem_range.mp hi),y⟩
  · rintro ⟨r,i⟩ _ ⟨s,j⟩ _ h
    cases h
    rfl
  · intro u hu
    obtain ⟨⟨r,i⟩,_,e⟩ := mem_image.mp (mem_filter.mp hu).1
    subst u
    obtain ⟨m,_,n⟩ := usable hu
    exact ⟨⟨r,i⟩,mem_sigma.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le n)⟩,rfl⟩
  · exact fun _ _ => rfl

variable (c : Table) (q : ℕ) (b : Bool)
def future (n t : ℕ) (a : State) (j : ℕ) :=
  if b then lowBill q (bill c) n t a j else highBill q (bill c) n t a

theorem futureNN (n t : ℕ) (a : State) (j : ℕ) : 0 ≤ future c q b n t a j := by
  cases b
  · simp only [future, Bool.false_eq_true, if_false]
    induction n generalizing t a with
    | zero => exact (bill c).meanNN _
    | succ n ih =>
      rw [highBill]
      exact sum_nonneg fun u _ => mul_nonneg ((bill c).grossNN _ _) (ih _ _)
  · simp only [future, if_true]
    induction n generalizing t a j with
    | zero => exact (bill c).savingNN _ _
    | succ n ih =>
      rw [lowBill]
      exact sum_nonneg fun u _ => sum_nonneg fun d _ =>
        mul_nonneg ((bill c).rebateNN _ _ _) (ih _ _ _)

theorem sameKey (n t : ℕ) (a : State) (r i j : ℕ) (h : n+t=13) :
    future c q b n (t+1) (advance t (mid q t a r) i) j =
      future c q b n (t+1) ((Step.mk a r i).after q) j := by
  by_cases e : t=13
  · have z : n=0 := by omega
    subst n
    rw [advance,if_pos e]
    rfl
  rw [mid,if_neg e,advance,if_neg e]
  rfl
#print axioms splitChoices
#print axioms sameKey
end
end Short2755.Primary.Trio.Track.Block.Flow
