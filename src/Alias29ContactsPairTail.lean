import Alias29ContactsPairAdvance
import Alias29ContactsTail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {X K : Type} {u d : ℕ} {p : X → Path} {key : X → K} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status}

variable {id : X → Fin u}

theorem totalHistory {b : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S b M g) : (S.card:ℚ) ≤ M := by
  cases g with
  | centered => exact sparseCount old.2
  | released a i wide mark =>
    have h := sparseCount old.2.1
    have c : 1 ≤ (prepaid wide mark:ℚ) := by
      have h := prepaidPos old.2.2.2.2.1
      have u := Nat.cast_pos.mp h
      exact_mod_cast (show 1≤prepaid wide mark from u)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg S.card) c).trans
      ((le_div_iff₀ (show (0:ℚ) < prepaid wide mark by linarith)).mp h)
  | pending =>
    have k := tailCount old.2.1 (Finset.Subset.refl S) (fun x => (id x,read (p x) 0 (44-0)))
      ((univ.erase (⟨(w.site 0).val,hw⟩ : Fin u)) ×ˢ univ)
      (fun x hx => mem_product.mpr ⟨mem_erase.mpr ⟨exclude hw old.2.2 x hx,mem_univ _⟩,mem_univ _⟩)
      (fun _ _ _ _ e => Prod.mk.inj e)
    rw [card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin,
      bitCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at k
    have z : 0 < ((u-1:ℕ):ℚ) := by rcases hu with rfl|rfl|rfl <;> norm_num
    refine le_of_mul_le_mul_right ?_ (show (0:ℚ) < 2^(44-0) by positivity)
    exact k.trans (le_of_eq (by field_simp))

def Status.pairRate : Status → ℚ
  | .centered => 0
  | .pending => 1/2048
  | .released a _ rad mark => enter (11-a) 0 (premium rad mark) / (2048:ℚ)
theorem Status.pairPos (g : Status) : 0 ≤ g.pairRate := by
  cases g <;> simp only [Status.pairRate] <;> positivity

theorem endCount (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) (sub : T ⊆ S)
    (r : Site) (hr : r ≠ w.site 44) (pair : Bool)
    (supp : if pair then ∀ x ∈ T, Demand (p x) w 44 else Support ((r.val:ℤ)-(w.site 44).val))
    (same : ∀ x ∈ T, (p x).site 44 = r) :
    (T.card:ℚ) ≤ M*(if pair then g.pairRate else g.guardRate) := by
  have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero];apply mul_nonneg nz;split;exact g.pairPos;exact g.guardPos
  cases g with
  | centered => exact absurd ((same x hx).symm.trans ((old.1 x (sub hx)).mpr rfl)) hr
  | pending =>
    let F := firstFiber u 44 (w.site 0).val r.val
    have k := tailCount old.2.1 sub (fun y => (id y,read (p y) 0 44)) F (by
      intro y hy
      obtain ⟨e,h⟩ := old.2.2 y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun g => e (Fin.ext (h.trans g)),?_⟩
      have q := position (p y) 0 44
      rw [zero_add,same y hy,h] at q
      exact q.symm) (fun _ _ _ _ e => Prod.mk.inj e)
    have f : (F.card:ℚ)*2048 ≤ ((u-1:ℕ):ℚ)*2^44 := by exact_mod_cast initialGuard hu hw r.isLt
    have z : 0 < ((u-1:ℕ):ℚ) := by rcases hu with rfl|rfl|rfl <;> norm_num
    simp only [Status.guardRate,Status.pairRate,ite_self]
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-0) by positivity)
    field_simp
    rw [Nat.sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left f nz]
  | released a i wide tag =>
    have t := old.2.2.1
    have j := old.2.2.2.1
    have o := old.2.2.2.2.1
    have u := old.2.2.2.2.2.1
    have l := old.2.2.2.2.2.2
    let d := 4*a+i+1
    have gap : 4*a+i+1+(44-d)=44 := by unfold d;omega
    let F := fiber ((p x).site d).val (44-d) r.val
    have k := tailCount old.2.1 sub (fun y => read (p y) d (44-d)) F (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have q := position (p y) (4*a+i+1) (44-d)
      rw [gap,same y hy,l y (sub hy) x (sub hx)] at q
      exact q.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
    have b : ceiling (2^(44-d))*2048 ≤ prepaid wide tag *
        (if pair then enter (11-a) 0 (premium wide tag) else guard (11-a) (premium wide tag)) * 2^(44-d) := by
      split
      · rename_i e;rw [if_pos e] at supp
        have h := supp x hx
        rw [←gap] at h
        have g := demandPrice (u x (sub hx)) h o j (show 0<4 by decide) (age:=11-a) (by omega)
        rw [←Nat.mul_assoc,Nat.mul_right_comm _ 2] at g
        omega
      · rename_i e;rw [if_neg e,←same x hx,←gap] at supp
        exact guardPrice (u x (sub hx)) supp o j (by omega)
    have f : (F.card:ℚ)*2048 ≤ (prepaid wide tag:ℚ) *
        ((if pair then enter (11-a) 0 (premium wide tag) else guard (11-a) (premium wide tag)):ℕ) * 2^(44-d) := by
      exact_mod_cast (Nat.mul_le_mul_right 2048 (show F.card ≤ _ from fiberCap ..)).trans b
    have z := prepaidPos o
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-d) by positivity)
    cases pair <;> simp only [Status.guardRate,Status.pairRate,Bool.false_eq_true,if_false,if_true] at f ⊢
    all_goals
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left f nz]

#print axioms totalHistory
#print axioms endCount
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
