import Uniform2754OrderedDebits
import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceExposure

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {n : ℕ} {a : Fin n → Return.Trace} {b : Fin (n+1) → Return.Trace}

theorem joined_more (h : ∀ i : Fin n, b i.succ = a i) (d t : ℕ) (x : Site)
    (e : joined36 a d t x) : joined36 b d t x := by
  induction d generalizing t x with
  | zero =>
    obtain ⟨i,u⟩ := e
    exact ⟨i.succ,by simpa only [at36,h] using u⟩
  | succ d ih =>
    intro bit
    rcases e bit with u | ⟨i,r⟩
    · exact Or.inl (ih _ _ u)
    exact Or.inr ⟨i.succ,by simpa only [at36,dir36,h] using r⟩

theorem guard_more (h : ∀ i : Fin n, b i.succ = a i) (v : End)
    (u : Guard (end36 a) v) : Guard (end36 b) v := by
  have lift (P : End → Prop) : (∃ i, P (end36 a i)) → ∃ j, P (end36 b j) := by
    rintro ⟨i,hi⟩
    exact ⟨i.succ,by simpa only [end36,h] using hi⟩
  refine ⟨lift (fun e => GuardS e v) u.1,lift (fun e => GuardT e v) u.2.1,?_⟩
  rcases u.2.2 with r | x
  · exact Or.inl (lift (fun e => GuardR e v) r)
  exact Or.inr fun d => lift (fun e => GuardX e v d) (x d)

variable (k : Fin 3) (y : Ticket)

theorem suffix_more (h : ∀ i : Fin n, b i.succ = a i) (u : suffix36 k y a) : suffix36 k y b := by
  refine ⟨guard_more h _ u.1,?_⟩
  intro t lo
  rcases u.2 t lo with j | ⟨i,r⟩
  · exact Or.inl (joined_more h _ _ _ j)
  exact Or.inr ⟨i.succ,by simpa only [at36,dir36,h] using r⟩

theorem tail_more (z : Fin n → Site) (p : Site) :
    tail36 (suffix36 k) y z ≤ tail36 (suffix36 k) y (Fin.cons p z : Fin (n+1) → Site) := by
  unfold tail36 probability
  conv_rhs =>
    rw [avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => Ticket)).symm,avgProd]
  refine le_trans (le_of_eq (avgConst _ (A := Ticket)).symm) ?_
  apply avgMono
  intro x
  apply avgMono
  intro w
  have mono : ∀ {P Q : Prop}, (P → Q) → Masks.ind P ≤ Masks.ind Q := by
    intro P Q h
    by_cases p : P
    · simp [Masks.ind,p,h p]
    by_cases q : Q <;> norm_num [Masks.ind,p,q]
  apply mono
  exact suffix_more k y (fun i => by simp [Fin.consEquiv_apply])

theorem terminal_step (n : ℕ) :
    terminalRate (suffix36 (n:=n) k) y ≤ terminalRate (suffix36 (n:=n+1) k) y := by
  unfold terminalRate
  conv_rhs =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Site)).sum_comp,Fintype.sum_prod_type,
      sum_comm]
  apply sum_le_sum
  intro z _
  refine le_trans ?_ (sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (tail_more k y z p) (show (0:ℚ) ≤ (1/2048)^(n+1) by positivity))
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Site = 2049 from Fintype.card_fin _,
      pow_succ]
  have nn : 0 ≤ (1/2048:ℚ)^n * tail36 (suffix36 k) y z :=
    mul_nonneg (by positivity) (probNN _)
  linarith only [nn]

theorem terminal_mono {n m : ℕ} (h : n ≤ m) :
    terminalRate (suffix36 (n:=n) k) y ≤ terminalRate (suffix36 (n:=m) k) y := by
  induction h with
  | refl => exact le_rfl
  | step u ih => exact ih.trans (terminal_step k y _)

#print axioms terminal_mono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open Short2755.Primary.RootGame.Alias29.Reentry

def At77 := ∀ k : Fin 3, avg (terminalRate (suffix36 (n:=77) k)) ≤ 1/2^25

theorem last_of_77 (h : At77) : LastEight := by
  intro x hx _
  have hn := (mem_Icc.mp (mem_product.mp (mem_product.mp hx).2).2).2
  exact le_trans (avgMono fun y => terminal_mono (width x) y hn) (h _)

#print axioms last_of_77
end Uniform2754.PriceBridge.OrderedReserve
