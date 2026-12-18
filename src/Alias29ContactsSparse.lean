import Alias29ContactsSegment
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {X K : Type} (p : X → Path)

/-- Suffix counting bound for arbitrary subfamilies with identical remaining directions.
The cost M is measured in counts of full direction tapes, per fixed key.
The key records the owner until the first activation, then becomes trivial. -/
def Sparse (key : X → K) (S : Finset X) (d : ℕ) (M : ℚ) : Prop :=
  ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, key x = key y ∧
    ∀ i, d ≤ i → i < 44 → (p x).dir i = (p y).dir i) →
    (T.card:ℚ) * 2^(44-d) ≤ M

def blank (_ : X) := ()

theorem injectionSparse {key : X → K} {S : Finset X}
    (inj : ∀ x ∈ S, ∀ y ∈ S, key x = key y →
      (∀ i, i < 44 → (p x).dir i = (p y).dir i) → x = y) :
    Sparse p key S 0 (2^44) := by
  intro T sub e
  have u : T.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    inj x (sub hx) y (sub hy) (e x hx y hy).1 (fun i => (e x hx y hy).2 i (Nat.zero_le _))
  calc
    _ ≤ (1:ℚ)*2^(44-0) := by gcongr;exact_mod_cast u
    _ = _ := by rw [one_mul,Nat.sub_zero]

theorem groupCount {B : Type} [DecidableEq B] (f : X → B) (S : Finset X) (F : Finset B)
    (h : ∀ x ∈ S, f x ∈ F) (M c : ℚ)
    (u : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, f x=f y) → (T.card:ℚ)*c ≤ M) :
    (S.card:ℚ)*c ≤ F.card*M := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=F) (fun x hx => h x hx),Nat.cast_sum,
    sum_mul,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  refine u _ (filter_subset ..) ?_
  intro x hx y hy
  exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem sparseStep {key : X → K} {S T : Finset X} {d n s : ℕ} {M : ℚ}
    {r : Run} {w : Path} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S)
    (models : ∀ x ∈ T, Models (p x) w s r)
    (span : r.first ≤ r.finalBit) (time : d+n=s+r.first) (last : s+r.finalBit ≤ 44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d n = read (p y) d n) :
    Sparse p blank T (s+r.finalBit) (F.card*M/2^(s+r.finalBit-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show 44-(s+r.finalBit)+(s+r.finalBit-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have hx' := u (v hx)
  have hy' := u (v hy)
  have a := agreement x hx' y hy' (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < d+n
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin n)
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  by_cases tail : s+r.finalBit ≤ i
  · exact (e x (v hx) y (v hy)).2 i tail hi
  have q := prescribed (models x hx') (n:=i-s) (by omega) (by omega)
  have z := prescribed (models y hy') (n:=i-s) (by omega) (by omega)
  rw [show s+(i-s)=i by omega] at q z
  exact q.trans z.symm

theorem sparseMono {key : X → K} {S T : Finset X} {d : ℕ} {M N : ℚ}
    (old : Sparse p key S d M) (sub : T ⊆ S) (h : M ≤ N) :
    Sparse p key T d N := fun V v e => (old V (v.trans sub) e).trans h

theorem sparseNonneg {key : X → K} {S : Finset X} {d : ℕ} {M : ℚ}
    (old : Sparse p key S d M) : 0 ≤ M := by
  simpa using old ∅ (empty_subset _) (by simp)

theorem scale {n d s L : ℕ} {F R M : ℚ} {r : Run} (vr : r.valid) (dr : r ≠ .dark)
    (time : d+n=s+r.first) (hM : 0 ≤ M)
    (h : F ≤ R * 2^(n+r.toll)) (size : L=s+r.finalBit-d) :
    F*M/2^L ≤ M*R*((r.atom 1).copies:ℚ)/16 := by
  obtain ⟨span,_,_⟩ := Run.span vr dr
  have y : ((r.atom 1).copies:ℚ) * 2^(r.finalBit-r.first-r.toll) = 16 := by
    exact_mod_cast (show (r.atom 1).copies * 2^(r.finalBit-r.first-r.toll)=16 by
      simpa using Run.weight vr 1)
  rw [show L=n+r.toll+(r.finalBit-r.first-r.toll) by omega,pow_add]
  calc
    _ ≤ R * 2^(n+r.toll)*M / (2^(n+r.toll)*2^(r.finalBit-r.first-r.toll)) := by gcongr
    _ = _ := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -M*R*2^(n+r.toll) * y
#print axioms sparseStep
#print axioms scale
end Short2755.Primary.RootGame.Alias29.Reentry
