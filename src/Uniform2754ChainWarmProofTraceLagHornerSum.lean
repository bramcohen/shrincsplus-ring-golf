import Uniform2754ChainWarmProofTraceLagHornerSupport
namespace WarmCore.Intake.Light.Lag.Horner
open Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
variable {R : Type} [CommSemiring R]

theorem sum_range_flat {A : Type} (n : ℕ) (f : ℕ → List A) (g : A → R) :
    (((List.range n).flatMap f).map g).sum = ∑ i ∈ range n, ((f i).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,
        ih,sum_range_succ];simp

def columnC (q L : ℕ) (rich : Bool) (x : R) (n : ℕ) (z : Point × ℕ) :=
  (z.2:R)*(ordinary q L x)^(n-z.1.c) *
    (promoted q L rich 2 x)^z.1.C * (promoted q L rich 1 x)^(z.1.c-z.1.C)

theorem entryC_sum (q L k i g F G : ℕ) (rich : Bool) (x : R) (n word : ℕ) :
    ((entriesC k i g F G n word).map (columnC q L rich x n)).sum =
      baseSum q L rich n word x (n+1) := by
  rw [base_expand,entriesC,sum_range_flat]
  apply sum_congr rfl
  intro j _
  simp only [columnC,slotSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,pow_zero,mul_one,pow_one,Nat.sub_zero,Nat.add_sub_cancel,
    show n-(j+1)=n-j-1 by omega]
  ring

def columnG (q L : ℕ) (rich : Bool) (x : R) (n t : ℕ) (z : Point × ℕ) :=
  columnC q L rich x (n-z.1.g) z *
    (if z.1.G=0 then arrive (gkeep q L 2 x) z.1.g t
      else hit (gkeep q L 2 x) (gkeep q L 4 x) (z.1.g-z.1.G) t)

theorem mul_map {A : Type} (D : List A) (f : A → R) (z : R) :
    (D.map (fun a => f a * z)).sum = (D.map f).sum*z := by
  induction D <;> simp_all [add_mul]

theorem entryC_mem (k i g F G n word : ℕ) (z : Point × ℕ)
    (hz : z ∈ entriesC k i g F G n word) :
    z.1.i=i ∧ z.1.g=g ∧ z.1.F=F ∧ z.1.G=G := by
  simp only [entriesC,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hz
  obtain ⟨_,_,rfl|rfl⟩ := hz <;> simp

theorem entryCG_sum (q L k i g F G : ℕ) (rich : Bool) (x : R) (n t word : ℕ) :
    ((entriesC k i g F G (n-g) word).map (columnG q L rich x n t)).sum =
      baseSum q L rich (n-g) word x (n-g+1) *
        (if G=0 then arrive (gkeep q L 2 x) g t
          else hit (gkeep q L 2 x) (gkeep q L 4 x) (g-G) t) := by
  rw [←entryC_sum _ _ k i g F G,←mul_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨_,hg,_,hG⟩ := entryC_mem _ _ _ _ _ _ _ _ hz
  rw [columnG,hg,hG]

theorem entryG_sum (q L k i F : ℕ) (rich : Bool) (x : R) (n t : ℕ) (V : Lines) :
    ((entriesG k i F n V).map (columnG q L rich x n t)).sum = gsum q L rich n t x V := by
  rw [entriesG,sum_range_flat,gsum_ribbon,expand_coeff,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro g _
  dsimp only
  rw [List.map_append,List.sum_append,entryCG_sum]
  simp only [gleft,gright,if_true,List.getD,List.getElem?_eq_getElem g.isLt,Option.getD_some]
  by_cases h : g.val<n
  · rw [if_pos h,show n-g.val-1=n-(g.val+1) by omega,entryCG_sum]
    simp only [Nat.add_sub_cancel,show n-g.val-1+1=n-g.val by omega,
      Nat.one_ne_zero,if_false,show n-(g.val+1)=n-g.val-1 by omega]
  · rw [if_neg h,show n-g.val=0 by omega]
    simp [baseSum]

#print axioms entryG_sum
