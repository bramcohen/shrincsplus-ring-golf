import Uniform2754OrdinaryHistoryProbeRatio
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
namespace Compare
variable {A B S T : Type} [Fintype A] [Fintype B] {n d : ℕ}
abbrev Trace (A B : Type) (d : ℕ) := (Fin d → A) × B
abbrev Data (A B : Type) (d n : ℕ) := Fin n → Trace A B d

def total (M : Machine A B S) (s : S) (f : Data A B d n → ℚ) :=
  ∑ x,f x * ∏ i,M.price s (List.ofFn (x i).1) (x i).2

variable {M : Machine A B S} {L : Machine A B T}
theorem Ratio.total (R : Ratio M L) {s : S} {t : T} (live : R.live d s t)
    (f : Data A B d n → ℚ) (h : ∀ x,0 ≤ f x) :
    Compare.total M s f ≤ R.bound d s t ^ n * Compare.total L t f := by
  unfold Compare.total
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (h x)
  have u (i : Fin n) : M.price s (List.ofFn (x i).1) (x i).2 ≤
      R.bound d s t * L.price t (List.ofFn (x i).1) (x i).2 := by
    simpa only [List.length_ofFn] using
      R.sound (List.ofFn (x i).1) (x i).2 s t (by simpa only [List.length_ofFn] using live)
  have z := Finset.prod_le_prod (s:=univ) (fun i _ => M.positive s (List.ofFn (x i).1) (x i).2)
    (fun i _ => u i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using z

theorem enclosure (R : Ratio M L) (U : Ratio L M) {s : S} {t : T}
    (live : R.live d s t) (other : U.live d t s)
    (f : Data A B d n → ℚ) (h : ∀ x,0 ≤ f x) :
    total M s f ≤ R.bound d s t ^ n * total L t f ∧
    R.bound d s t ^ n * total L t f ≤ (R.bound d s t * U.bound d t s) ^ n * total M s f := by
  refine ⟨R.total live f h,?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (U.total other f h) (pow_nonneg (R.pos _ _ _ live) n)

end Compare
end

namespace Compare
variable {A B S T : Type} {M : Machine A B S} {L : Machine A B T}
variable (R : Ratio M L) (U : Ratio L M)

def represents (n : ℕ) (limit : ℚ) (s : S) (t : T) :=
  R.live n s t ∧ U.live n t s ∧ R.bound n s t * U.bound n t s ≤ limit

def read (K : Machine A B S) (s : S) {n : ℕ} (z : Trace A B n) :=
  K.price s (List.ofFn z.1) z.2

variable {n : ℕ} {limit : ℚ} {s s' : S} {t : T}
theorem cross (h : represents R U n limit s t) (u : represents R U n limit s' t)
    (x : Trace A B n) :
    read M s x ≤ (R.bound n s t * U.bound n t s') * read M s' x := by
  have a : read M s x ≤ R.bound n s t * read L t x := by
    simpa only [read,List.length_ofFn] using R.sound (List.ofFn x.1) x.2 s t
      (by simpa only [List.length_ofFn] using h.1)
  have b : read L t x ≤ U.bound n t s' * read M s' x := by
    simpa only [read,List.length_ofFn] using U.sound (List.ofFn x.1) x.2 t s'
      (by simpa only [List.length_ofFn] using u.2.1)
  rw [mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (R.pos _ _ _ h.1))

theorem separation (h : represents R U n limit s t) (u : represents R U n limit s' t)
    (x y : Trace A B n) :
    read M s x * read M s' y ≤ limit^2 * (read M s' x * read M s y) := by
  have g (a : S) (z : Trace A B n) : 0 ≤ read M a z := M.positive _ _ _
  have e := cross R U h u x
  have f := cross R U u h y
  refine (mul_le_mul e f (g _ _) ((g _ _).trans e)).trans ?_
  rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (g _ _) (g _ _))
  have r := mul_nonneg (R.pos _ _ _ h.1) (U.pos _ _ _ h.2.1)
  have l := mul_nonneg (R.pos _ _ _ u.1) (U.pos _ _ _ u.2.1)
  rw [sq]
  refine le_trans ?_ (mul_le_mul h.2.2 u.2.2 l (r.trans h.2.2))
  exact le_of_eq (by ring)

end Compare
end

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

end Compare
end

namespace Compare
def Offered (j : ℕ) (k : Fin 3) (r : Ticket) (n : ℕ) (p : ℚ) :=
  ∃ (d : ℕ) (A B T : Type) (_ : Fintype A) (_ : Fintype B)
    (report : Ticket → Trace A B d) (fee : Data A B d n → ℚ)
    (M : Machine A B T) (t : T) (R : Ratio (trie report) M),
    (∀ x,0 ≤ fee x) ∧ (∀ a : Bucket n,deepAt j k n a r → 1 ≤ fee (report ∘ a)) ∧
    R.live d [] t ∧ R.bound d [] t ^ n * total M t fee ≤ p

variable {j n : ℕ} {k : Fin 3}
theorem localUpper {r : Ticket} {p : ℚ} (w : Offered j k r n p) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ p := by
  obtain ⟨d,A,B,T,fa,fb,f,g,M,t,R,pos,support,h,price⟩ := w
  refine le_trans ?_ ((R.total h g pos).trans price)
  rw [←trieCost]
  apply avgMono
  intro x
  unfold Masks.ind
  split
  · exact support x (by assumption)
  exact pos _

theorem ordinaryUpper (p : Ticket → ℚ) (w : ∀ r,Offered j k r n (p r)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg p := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  exact mul_le_mul_of_nonneg_left (avgMono fun x => localUpper (w x)) (Load.capPos k)

end Compare
end

namespace Compare
variable {A B T E : Type} [Fintype A] [Fintype B] [Fintype E] {d n : ℕ}
variable (M : Machine A B T) (s : T)

def single (g : Trace A B d → ℚ) := ∑ x,g x * read M s x
theorem pure (g : Trace A B d → ℚ) (n : ℕ) :
    total M s (fun x : Data A B d n => ∏ i,g (x i)) = (single M s g) ^ n := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (a : Trace A B d) => g a * read M s a)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [single,e,total]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  rfl

def series (w : E → ℚ) (g : E → Trace A B d → ℚ) (x : Data A B d n) :=
  ∑ z,w z * ∏ i,g z (x i)

theorem seriesCost (w : E → ℚ) (g : E → Trace A B d → ℚ) (n : ℕ) :
    total M s (series (n:=n) w g) = ∑ z,w z * (single M s (g z)) ^ n := by
  simp_rw [←pure M s _ n]
  unfold total series
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

end Compare
end

namespace Compare
variable {A B T : Type} [Fintype A] [Fintype B] {d : ℕ}
variable (M : Machine A B T)
def grid (g : Fin d → A → ℚ) (u : B → ℚ) (x : Trace A B d) :=
  (∏ i,g i (x.1 i)) * u x.2

def iterate (u : B → ℚ) : (m : ℕ) → (Fin m → A → ℚ) → T → ℚ
  | 0,_,s => ∑ b,u b * M.endPrice s b
  | m+1,g,s => ∑ a,(g 0 a * M.cost s a) * iterate u m (fun i => g i.succ) (M.next s a)

theorem gridPrice (u : B → ℚ) (g : Fin d → A → ℚ) (s : T) :
    single M s (grid g u) = iterate M u d g s := by
  induction d generalizing s with
  | zero =>
    rw [single,Fintype.sum_prod_type,iterate]
    simp [grid,read,Machine.price]
  | succ d ih =>
    rw [single,Fintype.sum_prod_type,iterate]
    let e := Fin.consEquiv (fun _ : Fin (d+1) => A)
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    rw [←ih,single,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    have l : List.ofFn (e (a,w)) = a :: List.ofFn w := by
      rw [List.ofFn_succ]
      simp [e]
    simp only [grid,read,Fin.prod_univ_succ,l,Machine.price]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    ring

end Compare
end

namespace Compare
structure Hidden (A B S : Type) where
  edge : ℕ → S → A → S → ℚ
  emit : S → B → ℚ
  safe : ∀ n s a t,0 ≤ edge n s a t
  safeEnd : ∀ s b,0 ≤ emit s b

variable {A B S T : Type} [Fintype S] [Fintype T]
variable (K : Hidden A B S) (H : Hidden A B T)

def Hidden.score : S → List A → B → ℚ
  | s,[],b => K.emit s b
  | s,a::w,b => ∑ r,K.edge w.length s a r * Hidden.score r w b

theorem Hidden.pos (s : S) (w : List A) (b : B) : 0 ≤ K.score s w b := by
  induction w generalizing s with
  | nil => exact K.safeEnd s b
  | cons a w ih =>
    rw [Hidden.score]
    exact sum_nonneg (fun r _ => mul_nonneg (K.safe _ _ _ _) (ih _))

structure Mixture where
  basis : ℕ → S → T → ℚ
  positive : ∀ n s t,0 ≤ basis n s t
  last : ∀ s b,K.emit s b ≤ ∑ t,basis 0 s t * H.emit t b
  step : ∀ n s a v,(∑ r,K.edge n s a r * basis n r v) ≤
    ∑ t,basis (n+1) s t * H.edge n t a v

variable {K H}
theorem Mixture.bound (F : Mixture K H) (s : S) (w : List A) (b : B) :
    K.score s w b ≤ ∑ t,F.basis w.length s t * H.score t w b := by
  induction w generalizing s with
  | nil => exact F.last s b
  | cons a w ih =>
    simp only [Hidden.score,List.length_cons]
    refine le_trans (sum_le_sum (s:=univ) (fun r _ =>
      mul_le_mul_of_nonneg_left (ih r) (K.safe w.length s a r))) ?_
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm,sum_comm (s:=univ (α:=T)) (t:=univ (α:=T))]
    apply sum_le_sum
    intro v _
    rw [←sum_mul,←sum_mul]
    exact mul_le_mul_of_nonneg_right (F.step _ _ _ _) (H.pos _ _ _)

end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
