import Uniform2754OrderedFixedTapes
import Uniform2754OrderedFixedWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {site : Site} {j : ℕ} {bits : ℕ → Bool}

/-- Pin the current site and an arbitrary observed prefix. The suffix remains free. -/
def frozen (site : Site) (s j : ℕ) (bits : ℕ → Bool) :=
  (fixedTapes s j bits).image (fun t : Tape => (Coins.backward t s site,t))

theorem frozenCount (bound : s+j ≤ 46) :
    (frozen site s j bits).card = 2^(46-j) := by
  rw [frozen,card_image_of_injective _ (by intro t u eq;exact congrArg Prod.snd eq)]
  exact fixedTapesCount bound _

theorem frozenStart (mem : y∈frozen site s j bits) : (play y).site s=site := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp mem
  exact Coins.right _ _ _

theorem frozenBits (bound : s+j ≤ 46) (mem : y∈frozen site s j bits)
    (b : ℕ) (hb : b<j) : (play y).dir (s+b)=bits b := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
  exact (written bound bits t).mp ht b hb

theorem frozenStable (bound : s+j ≤ 44) : stable (frozen site s j bits) := by
  intro x hx c
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨swapEnds t c,?_,Prod.ext (swapBack t c site (by omega)) rfl⟩
  apply (written (by omega) _ _).mpr
  intro b hb
  rw [swapBit t c (by omega)]
  exact (written (by omega) _ _).mp ht b hb

theorem frozenSparse (bound : s+j ≤ 44) :
    Sparse play blank (frozen site s j bits) (s+j) ((frozen site s j bits).card:ℚ) := by
  rw [frozenCount (by omega),Nat.cast_pow,Nat.cast_ofNat]
  refine fixedWindow bound (fun _ hx _ hy => (frozenStart hx).trans (frozenStart hy).symm) ?_
  intro x hx y hy i lo hi
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact (frozenBits (by omega) hx b (by omega)).trans (frozenBits (by omega) hy b (by omega)).symm
#print axioms frozenStable
#print axioms frozenSparse
end

section
variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {site : Site} {j : ℕ} {bits : ℕ → Bool}

variable {X Y : Type} {D : Finset X} {p : X → Contacts.Path} {r : ℕ}

abbrev TailBits (r : ℕ) := Fin (44-r) → Bool

def suffixBits (p : X → Contacts.Path) (r : ℕ) (x : X) : TailBits r :=
  fun i => (p x).dir (r+i.val)

theorem suffixEq {x y : X} (e : suffixBits p r x=suffixBits p r y)
    (i : ℕ) (lo : r ≤ i) (hi : i<44) : (p x).dir i=(p y).dir i := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact congrFun e ⟨b,by omega⟩

theorem suffixCount (sp : Sparse p blank D r D.card) (c : TailBits r) :
    ((D.filter fun x => suffixBits p r x=c).card:ℚ) * 2^(44-r) = D.card := by
  let N (b : TailBits r) := ((D.filter fun x => suffixBits p r x=b).card:ℚ)
  have bound (b : TailBits r) : N b * 2^(44-r) ≤ D.card := by
    refine sp _ (filter_subset _ _) ?_
    intro x hx y hy
    exact ⟨rfl,suffixEq ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
  have total : ∑ b, N b = (D.card:ℚ) := by
    have e := sum_fiberwise (s:=D) (g:=suffixBits p r) (fun _ => (1:ℚ))
    simpa only [N,sum_const,nsmul_eq_mul,mul_one] using e
  refine (bound c).antisymm ?_
  by_contra! fail
  have strict : (∑ b,N b * 2^(44-r)) < ∑ _ : TailBits r,(D.card:ℚ) :=
    sum_lt_sum (fun b _ => bound b) ⟨c,mem_univ _,fail⟩
  rw [←sum_mul,total,sum_const,nsmul_eq_mul,card_univ] at strict
  have cards : Fintype.card (TailBits r)=2^(44-r) := by simp [TailBits]
  rw [cards,Nat.cast_pow,Nat.cast_ofNat,mul_comm] at strict
  exact (lt_irrefl _ strict)
#print axioms suffixCount
end

section
variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {site : Site} {j : ℕ} {bits : ℕ → Bool}

variable {X Y : Type} {D : Finset X} {p : X → Contacts.Path} {r : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Finset X} {P : I → X → Contacts.Path} {u : I → ℕ}

def tails (P : I → X → Contacts.Path) (u : I → ℕ) (x : I → X) :=
  fun i => suffixBits (P i) (u i) (x i)

theorem tailsCount (sp : ∀ i,Sparse (P i) blank (A i) (u i) (A i).card)
    (c : ∀ i,TailBits (u i)) :
    (((Fintype.piFinset A).filter fun x => tails P u x=c).card:ℚ) *
        (∏ i,(2:ℚ)^(44-u i)) = (Fintype.piFinset A).card := by
  have split : ((Fintype.piFinset A).filter fun x => tails P u x=c) =
      Fintype.piFinset (fun i => (A i).filter fun x => suffixBits (P i) (u i) x=c i) := by
    ext x
    rw [mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨mem,eq⟩ i
      exact mem_filter.mpr ⟨mem i,congrFun eq i⟩
    intro mem
    exact ⟨fun i => (mem_filter.mp (mem i)).1, funext fun i => (mem_filter.mp (mem i)).2⟩
  rw [split,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod,
    ←prod_mul_distrib]
  exact prod_congr rfl fun i _ => suffixCount (sp i) (c i)
#print axioms tailsCount
end

section
variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {site : Site} {j : ℕ} {bits : ℕ → Bool}

variable {X Y : Type} {D : Finset X} {p : X → Contacts.Path} {r : ℕ}

theorem byFibers {Z : Type} [Fintype Z] [DecidableEq Z] {T : Finset Y} {M : ℚ} (pos : 0 < M)
    (f : X → Z) (g : Y → Z) (F : X → ℚ) (G : Y → ℚ)
    (source : D.Nonempty) (target : T.Nonempty)
    (left : ∀ c,((D.filter fun x => f x=c).card:ℚ)*M=D.card)
    (right : ∀ c,((T.filter fun y => g y=c).card:ℚ)*M=T.card)
    (step : ∀ x∈D,∀ y∈T,f x=g y → F x ≤ G y) :
    (∑ x∈D,F x) / D.card ≤ (∑ y∈T,G y) / T.card := by
  rw [div_le_div_iff₀ (by exact_mod_cast card_pos.mpr source) (by exact_mod_cast card_pos.mpr target),
    ←sum_fiberwise (s:=D) (g:=f),←sum_fiberwise (s:=T) (g:=g),sum_mul,sum_mul]
  apply sum_le_sum
  intro c _
  rw [←left c,←right c,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ pos.le
  let L := D.filter fun x => f x=c
  let R := T.filter fun y => g y=c
  have aux : (∑ x∈L,∑ _ ∈ R,F x) ≤ ∑ y∈R,∑ _ ∈ L,G y := by
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    exact sum_le_sum fun x hx => step x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at aux
  change (∑ x∈L,F x) * (R.card:ℚ) ≤ (∑ y∈R,G y) * (L.card:ℚ)
  rw [mul_comm _ (R.card:ℚ),mul_comm _ (L.card:ℚ)]
  exact aux
#print axioms byFibers
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
