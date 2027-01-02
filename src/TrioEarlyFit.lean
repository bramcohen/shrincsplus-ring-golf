import TrioEarlySites
import TrioEarlyMoment
namespace Short2755.Primary.TrioCross
noncomputable section
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def band (a b : ℕ) := (range b).image fun n => (a+n)%2049
def leftSet (z : ℕ) := (range 32).image fun t => (1985*(z+2049-t))%2049
def rightSet (y : ℕ) := band (64*y) 64
def outer (y : ℕ) := band (64*y+2047) 68
def tri (v : ℕ) := ({v%2049,(v+1024)%2049,(v+1025)%2049}:Finset ℕ)
theorem triSize (v) : (tri v).card ≤ 3 := by
  unfold tri
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
theorem triMem (x y : ℕ) : close x y ↔ x%2049 ∈ tri y := by simp [close,tri]
theorem triSymm (x y : ℕ) (h : close x y) : close y x := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr (by omega))
  exact .inr (.inl (by omega))
theorem triCount {A : Finset ℕ} {a b c : ℕ}
    (h : a ∈ A → b ∈ A → False) : (A ∩ {a,b,c}).card ≤ 2 := by
  by_cases ha : a ∈ A
  · have no := h ha
    have sub : A ∩ {a,b,c} ⊆ ({a,c}:Finset ℕ) := by
      intro x hx
      simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
      rcases hx.2 with e|e|e
      · exact Or.inl e
      · exact absurd (e ▸ hx.1) no
      exact Or.inr e
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have sub : A ∩ {a,b,c} ⊆ ({b,c}:Finset ℕ) := by
    intro x hx
    simp only [mem_inter,mem_insert,mem_singleton] at hx ⊢
    rcases hx.2 with e|e
    · exact absurd (e ▸ hx.1) ha
    exact e
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
theorem rightTwo (y v : ℕ) : (rightSet y ∩ tri v).card ≤ 2 := by
  apply triCount
  intro ha hb
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  simp only [mem_range] at ha hb
  omega
theorem leftFact (z t u : ℕ) (ht : t<32) (e : (1985*(z+2049-t))%2049 = u%2049) :
    (32*u+t)%2049=z%2049 := by
  rw [←Nat.mod_add_mod,←Nat.mul_mod_mod,←e,Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mod_add_mod]
  omega
theorem leftTwo (z v : ℕ) : (leftSet z ∩ tri v).card ≤ 2 := by
  rw [show tri v = ({(v+1024)%2049,(v+1025)%2049,v%2049}:Finset ℕ) by
    ext; simp [tri]; tauto]
  apply triCount
  intro ha hb
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  have fa := leftFact z _ _ (mem_range.mp ha) ea
  have fb := leftFact z _ _ (mem_range.mp hb) eb
  simp only [mem_range] at ha hb
  clear ea eb
  omega
theorem leftMem (x t : ℕ) (ht : t<32) : x%2049 ∈ leftSet ((32*x+t)%2049) := by
  refine mem_image.mpr ⟨t,mem_range.mpr ht,?_⟩
  have m : (32*x+t)%2049+2049-t = (32*x+t)%2049+(2049-t) := by omega
  rw [m,←Nat.mul_mod_mod, Nat.mod_add_mod,Nat.mul_mod_mod]
  omega
def toss (v : ℕ) := 2*(v/2)+(1-v%2)
theorem tossInj {u v : ℕ} (h : toss u=toss v) : u=v := by
  unfold toss at h
  omega
theorem startMem (x : ℕ) : x/32%2049 ∈ leftSet (flippedEnd x) := by
  let t := toss x
  have a : t/32=x/32 := by unfold t toss; omega
  change x/32%2049 ∈ leftSet (t%2049)
  have h := leftMem (x/32) (t%32) (Nat.mod_lt _ (by decide))
  rw [show 32*(x/32)+t%32=t by omega] at h
  exact h
theorem endMem (n : ℕ) : n%2049 ∈ rightSet (n/64) := by
  exact mem_image.mpr ⟨n%64,mem_range.mpr (by omega),by rw [Nat.div_add_mod]⟩
end Early
end Window
end
noncomputable section
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def flag (p : Prop) : ℚ := if p then 1 else 0
theorem bounds (p) : 0 ≤ flag p ∧ flag p ≤ 1 := by unfold flag; split <;> norm_num
theorem flagOr (p q : Prop) : flag (p ∨ q) ≤ flag p+flag q := by
  by_cases hp : p <;> by_cases hq : q <;> norm_num [flag,hp,hq]
theorem atomImage (f : Draw → ℕ) (s : Finset ℕ) (inj : Function.Injective f)
    (P : Draw → Prop) (h : ∀ x, P x → f x ∈ s) :
    umean Draw (fun d => flag (P d)) ≤ s.card/2048 := by
  have c : (univ.filter P).card ≤ s.card :=
    card_le_card_of_injOn f (fun x hx => h x (mem_filter.mp hx).2) inj.injOn
  unfold umean flag
  simp only [sum_boole,Draw,Fintype.card_fin,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by norm_num)
variable {q : ℕ} (S : Finset (Fin q)) (r : Rates) (Z : Fin q → Draw → ℕ)
    (A T : ℕ → Prop) (N : ℕ → ℕ → Prop)
def potential (j : Fin q) (x : Batch q) :=
    T (Z j (x j)) ∧ ∃ k, k≠j ∧ N (Z j (x j)) (Z k (x k))
def model : Pool q where
  A j d := flag (A (Z j d))
  T j d := flag (T (Z j d))
  V j d := r.m*flag (A (Z j d) ∨ T (Z j d))
  F j x := flag (A (Z j (x j))) + flag (potential Z T N j x)
  E j k x := flag (T (Z j (x j)) ∧ N (Z j (x j)) (Z k (x k)))
theorem modelFit (nr : Sound r) (shape : r.m=1 ∨ r.m=2)
    (excl : ∀ j ∈ S, ∀ d, r.m=1 → A (Z j d) → T (Z j d) → False)
    (main : ∀ j ∈ S, umean Draw (fun d => flag (A (Z j d))) ≤ r.p)
    (raw : ∀ j ∈ S, umean Draw (fun d => r.m*flag (A (Z j d) ∨ T (Z j d))) ≤ r.raw)
    (alt : ∀ j ∈ S, umean Draw (fun d => flag (T (Z j d))) ≤ r.alt)
    (fix : ∀ j ∈ S, ∀ v, umean Draw (fun d => flag (T (Z j d) ∧ N (Z j d) v)) ≤ r.fixed)
    (other : ∀ k ∈ S, ∀ u, umean Draw (fun d => flag (N u (Z k d))) ≤ r.other) :
    Fits S r (model r Z A T N) := by
  refine ⟨nr,by rcases shape with h|h <;> linarith,main,raw,alt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj d
    exact ⟨(bounds _).1,mul_nonneg nr.m (bounds _).1,
      (mul_le_mul_of_nonneg_left (bounds _).2 nr.m).trans (mul_one _).le,(bounds _).1⟩
  · intro j hj x
    refine ⟨le_add_of_nonneg_right (bounds _).1,?_⟩
    have e := excl j hj (x j)
    have g : potential Z T N j x → T (Z j (x j)) := And.left
    simp only [model,flag]
    split_ifs <;> rcases shape with h|h <;> rw [h] <;> first | norm_num | grind
    all_goals grind
  · intro j hj x
    have e := excl j hj (x j)
    have g : potential Z T N j x → T (Z j (x j)) := And.left
    simp only [model,flag]
    split_ifs <;> rcases shape with h|h <;> rw [h] <;> norm_num
    all_goals grind
  · intro j hj x
    simp only [model,add_sub_cancel_left]
    have nn (k : Fin q) (_ : k ∈ univ.erase j) : 0 ≤ flag (T (Z j (x j)) ∧ N (Z j (x j)) (Z k (x k))) :=
      (bounds _).1
    by_cases h : potential Z T N j x
    · apply le_trans _ (single_le_sum nn (mem_erase.mpr ⟨h.2.choose_spec.1,mem_univ _⟩))
      simp [flag,h,h.1,h.2.choose_spec.2]
    simpa [flag,h] using sum_nonneg nn
  · exact fun _ _ _ _ _ => (bounds _).1
  · intro j hj k hk x
    have ne : k ≠ j := fun e => hk (e.symm ▸ hj)
    simpa only [model,Function.update_self,Function.update_of_ne ne] using fix j hj (Z k (x k))
  · intro j hj k hk ne x
    simp only [model,Function.update_self,Function.update_of_ne (Ne.symm ne)]
    by_cases t : T (Z j (x j))
    · simpa only [t,true_and,show flag (T (Z j (x j)))=1 by simp [flag,t],mul_one,
        show flag True=1 by simp [flag]] using other k hk (Z j (x j))
    simp [t,flag,umean_const]
end Early
end Window
end
end Short2755.Primary.TrioCross
