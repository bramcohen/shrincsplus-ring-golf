import Alias29ContactsAdvance
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {X K : Type} {u d : ℕ} {p : X → Path} {key : X → K} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Stage}

theorem tailCount {B : Type} [DecidableEq B] (old : Sparse p key S d M)
    (sub : T ⊆ S) (f : X → B) (F : Finset B) (h : ∀ x ∈ T, f x ∈ F)
    (eq : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d (44-d) = read (p y) d (44-d)) :
    (T.card:ℚ)*2^(44-d) ≤ F.card*M := by
  apply groupCount f T F h
  intro V v same
  apply old V (v.trans sub)
  intro x hx y hy
  have a := eq x (v hx) y (v hy) (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i l r
  have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin (44-d))
  simp only [read,show d+(i-d)=i by omega] at q
  exact q

theorem sparseCount (old : Sparse p blank S d M) : (S.card:ℚ) ≤ M := by
  have k := tailCount old (Finset.Subset.refl S) (fun x => read (p x) d (44-d)) univ
    (fun _ _ => mem_univ _) (fun _ _ _ _ e => ⟨rfl,e⟩)
  rw [card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ M] at k
  exact le_of_mul_le_mul_right k (by positivity)

variable {id : X → Fin u}

theorem exclude (hw : (w.site 0).val < u)
    (origin : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (id x).val)
    (x : X) (hx : x ∈ S) : id x ≠ ⟨(w.site 0).val,hw⟩ :=
  fun e => (origin x hx).1 (Fin.ext ((origin x hx).2.trans (congrArg Fin.val e)))

theorem totalHistory {b : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S b M g) : (S.card:ℚ) ≤ M := by
  cases g with
  | centered => exact sparseCount old.2
  | released a i wide mark =>
    have h := sparseCount old.2.1
    have c : 1 ≤ (credit wide mark:ℚ) := by exact_mod_cast charged wide mark
    exact (le_mul_of_one_le_right (Nat.cast_nonneg S.card) c).trans
      ((le_div_iff₀ (show (0:ℚ) < credit wide mark by linarith)).mp h)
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

theorem chargedTail (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) (sub : T ⊆ S)
    (r : Site) (hr : r ≠ w.site 44) (supp : Support ((r.val:ℤ)-(w.site 44).val))
    (same : ∀ x ∈ T, (p x).site 44 = r) :
    (T.card:ℚ) ≤ M*g.guardRate := by
  have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simpa using mul_nonneg nz g.guardPos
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
    rw [Stage.guardRate]
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-0) by positivity)
    field_simp
    rw [Nat.sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left f nz]
  | released a i wide tag =>
    have t := old.2.2.1
    have j := old.2.2.2.1
    have u := old.2.2.2.2
    let d := 4*a+i+1
    have gap : 4*a+i+1+(44-d)=44 := by unfold d;omega
    let F := fiber ((p x).site d).val (44-d) r.val
    have k := tailCount old.2.1 sub (fun y => read (p y) d (44-d)) F (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have q := position (p y) (4*a+i+1) (44-d)
      rw [gap,same y hy,sameSite w (u y (sub hy)) (u x (sub hx))] at q
      exact q.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
    rw [←same x hx] at supp
    have b := terminal _ w (u x (sub hx)) supp j gap tag
    have f : (F.card:ℚ)*2048 ≤ (credit wide tag:ℚ) * terminalRate (11-a) tag * 2^(44-d) := by
      exact_mod_cast (Nat.mul_le_mul_right 2048 (show F.card ≤ _ from fiberCap ..)).trans b
    have z : 0 < (credit wide tag:ℚ) := Nat.cast_pos.mpr (charged ..)
    rw [Stage.guardRate]
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-d) by positivity)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left f nz]
#print axioms totalHistory
#print axioms chargedTail
end Short2755.Primary.RootGame.Alias29.Reentry
