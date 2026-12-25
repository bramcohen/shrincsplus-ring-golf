import Alias29PortNode
open Finset BigOperators ShrincsGolfCandidate.Match
namespace Uniform2752.Clash
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def residue (N m : ℕ) (hm : 0 < m) (v : Fin N) : Fin m :=
  ⟨v.val % m, Nat.mod_lt _ hm⟩

theorem buckets (N m : ℕ) (hm : 0 < m) (r : Fin m) :
    #{v | residue N m hm v = r} ≤ N/m+1 := by
  suffices h : #{v | residue N m hm v = r} ≤ #(range (N/m+1)) by simpa using h
  apply card_le_card_of_injOn (fun v : Fin N => v.val/m)
  · exact fun v _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
  intro u hu v hv e
  have h := congrArg Fin.val (((mem_filter.1 hu).2).trans ((mem_filter.1 hv).2).symm)
  change u.val % m = v.val % m at h
  apply Fin.ext
  calc
    u.val = u.val%m + m*(u.val/m) := (Nat.mod_add_div _ _).symm
    _ = v.val%m + m*(v.val/m) := by rw [h,show u.val/m = v.val/m from e]
    _ = v.val := Nat.mod_add_div _ _

abbrev Limb (l : ℕ) := Fin (2^64) × Fin (2^l)

def limb (N l : ℕ) (x : Fin (N) × Fin (2^l)) : Fin (131 * 2^l) :=
  finProdFinEquiv (residue _ 131 (by decide) x.1,x.2)

theorem limbCard (N l : ℕ) (r : Fin (131 * 2^l)) :
    #{v | limb N l v = r} ≤ N/131+1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=131) (n:=2^l)).surjective r
  refine le_trans ?_ (buckets (N) 131 (by decide) a)
  apply card_le_card_of_injOn (fun v => v.1)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst ((finProdFinEquiv (m:=131) (n:=2^l)).injective (mem_filter.mp hx).2)⟩
  intro x hx y hy h
  exact Prod.ext h (congrArg (fun z : Fin 131 × Fin (2^l) => z.2) ((finProdFinEquiv (m:=131) (n:=2^l)).injective
    (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)))

section Clash
open scoped Classical
variable {l : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]

theorem reducedAtom (hl : l = 119 ∨ l = 120) (z : Fin (131 * 2^l)) :
    pr (fun v : Limb l => limb (2^64) l v = z) ≤ 1/2^126 := by
  rw [pr_card]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (limbCard _ _ z))
    (Nat.cast_nonneg _)).trans ?_
  rcases hl with rfl|rfl <;> norm_num [Limb,Fintype.card_prod]

theorem pairClash (hl : l = 119 ∨ l = 120) (x y : γ) (hxy : x ≠ y) :
    pr (fun h : γ → Limb l => limb (2^64) l (h y) = limb (2^64) l (h x)) ≤ 1/2^126 := by
  let a : Bool → γ := fun b => if b then y else x
  have ha : Function.Injective a := by
    intro b c
    cases b <;> cases c <;> simp [a,hxy,Ne.symm hxy]
  let B := fun p : Limb l × Limb l => limb (2^64) l p.2 = limb (2^64) l p.1
  let E := Equiv.boolArrowEquivProd (Limb l)
  have hb : Bal (id : Limb l → Limb l) := by
    intro r
    have h : univ.filter (fun x => id x = r) = {r} := by ext x; simp
    rw [h,card_singleton,one_mul]
  have hp : pr B ≤ 1/2^126 := pr_prod_le _ _ (fun v => reducedAtom hl (limb _ _ v))
  rw [← pr_equiv E B] at hp
  exact le_trans (le_of_eq (ex_pull id hb a ha
    (fun f => @ite ℝ (B (E f)) (Classical.propDecidable _) 1 0))) hp

theorem groupClash {I : Type} [Fintype I] (hl : l = 119 ∨ l = 120)
    (a : I → γ) (small : Fintype.card I ≤ 32768) :
    pr (fun h : γ → Limb l => ∃ x y, a x ≠ a y ∧
        limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))) ≤ 1/2^96 := by
  let bad := fun p : I × I => fun h : γ → Limb l => a p.1 ≠ a p.2 ∧
    limb (2^64) l (h (a p.2)) = limb (2^64) l (h (a p.1))
  have u := pr_exists univ bad (1/2^126) (by
    rintro ⟨x,y⟩ _
    by_cases e : a x = a y
    · simp [bad,e,pr]
    · exact (pr_mono (fun _ h => h.2)).trans (pairClash hl _ _ e))
  refine (pr_mono (fun h ⟨x,y,b⟩ => ⟨(x,y),mem_univ _,b⟩)).trans (u.trans ?_)
  rw [card_univ,Fintype.card_prod]
  have c : (Fintype.card I : ℝ) ≤ 32768 := by exact_mod_cast small
  push_cast
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg _) c]

/-- Single group: the limb-clash event has probability at most 2^-80. -/
theorem collision_le {I : Type} [Fintype I] (hl : l = 119 ∨ l = 120)
    (a : I → γ) (small : Fintype.card I ≤ 32768) :
    pr (fun h : γ → Limb l => ∃ x y, a x ≠ a y ∧
        limb (2^64) l (h (a y)) = limb (2^64) l (h (a x))) ≤ 1/2^80 :=
  (groupClash hl a small).trans (by norm_num)
end Clash
end
#print axioms buckets
#print axioms limbCard
#print axioms reducedAtom
#print axioms pairClash
#print axioms groupClash
#print axioms collision_le

end Uniform2752.Clash
