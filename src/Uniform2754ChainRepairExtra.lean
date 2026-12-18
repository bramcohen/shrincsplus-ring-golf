import Uniform2754ChainRepairOuter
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


namespace SheetMass
variable {T F : Finset (Fin n)} {S : Finset Spot}

def routes (T : Finset (Fin n)) (S : Finset Spot) :=
  univ.filter fun a : ↥S ↪ Fin n => ∀ z,a z∈T

def toll (R : Fin n → Spot → ℚ) (a : ↥S ↪ Fin n) := ∏ z,R (a z) z.val

def all (R : Fin n → Spot → ℚ) (T : Finset (Fin n)) (S : Finset Spot) :=
  ∑ a∈routes T S,toll R a

theorem fresh (R : Fin n → Spot → ℚ) (S : Finset Spot)
    (h : ∀ i∈T,∀ z∈S,R i z=1/2048) :
    all R T S ≤ (T.card.descFactorial S.card:ℚ)*(1/2048:ℚ)^S.card := by
  let link (a : ↥S ↪ Fin n) (m : a∈routes T S) : ↥S ↪ ↥T :=
    ⟨fun z => ⟨a z,(mem_filter.mp m).2 z⟩,fun _ _ q => a.injective (congrArg Subtype.val q)⟩
  have le : (routes T S).card ≤ (univ : Finset (↥S ↪ ↥T)).card := by
    let e : ↥(routes T S) ↪ (↥S ↪ ↥T) :=
      ⟨fun x => link x.val x.property,fun a b h => Subtype.ext
        (Function.Embedding.ext (fun z => congrArg (fun t : ↥S ↪ ↥T => (t z).val) h))⟩
    simpa using Fintype.card_le_of_injective e e.injective
  rw [card_univ,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe] at le
  have eq (a : ↥S ↪ Fin n) (m : a∈routes T S) : toll R a=(1/2048:ℚ)^S.card := by
    simp only [toll,fun z => h _ ((mem_filter.mp m).2 z) _ z.property,
      prod_const,card_univ,Fintype.card_coe]
  unfold all
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)

def restrict (a : ↥S ↪ Fin n) (z : Spot) : ↥(S.erase z) ↪ Fin n :=
  ⟨fun t => a ⟨t.val,(mem_erase.mp t.property).2⟩,
    fun _ _ e => Subtype.ext (congrArg (fun x : ↥S => x.val) (a.injective e))⟩

theorem drop (R : Fin n → Spot → ℚ) (a : ↥S ↪ Fin n) (z : ↥S) :
    toll R a = R (a z) z.val * toll R (restrict a z.val) := by
  rw [toll,←mul_prod_erase _ _ (mem_univ z)]
  congr 1
  symm
  refine prod_bij (fun t _ => (⟨t.val,(mem_erase.mp t.property).2⟩ : ↥S)) ?_ ?_ ?_ ?_
  · exact fun t _ => mem_erase.mpr ⟨fun h => (mem_erase.mp t.property).1
      (congrArg Subtype.val h),mem_univ _⟩
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ↥S => x.val) h)
  · intro t h
    exact ⟨⟨t.val,mem_erase.mpr ⟨fun e => (mem_erase.mp h).1 (Subtype.ext e),t.property⟩⟩,mem_univ _,rfl⟩
  exact fun _ _ => rfl

variable {R : Fin n → Spot → ℚ}
theorem consume (pos : ∀ i z,0≤R i z) (i : Fin n) (T : Finset (Fin n)) (S : Finset Spot) :
    all R T S ≤ all R (T.erase i) S + ∑ z∈S,R i z*all R (T.erase i) (S.erase z) := by
  let seen := fun a : ↥S ↪ Fin n => ∃ z,a z=i
  have non {D : Finset Spot} (a : ↥D ↪ Fin n) : 0≤toll R a := prod_nonneg fun _ _ => pos _ _
  unfold all
  rw [←sum_filter_add_sum_filter_not (routes T S) seen,add_comm]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => non a)
    intro a h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,fun z => mem_erase.mpr ⟨fun t => e ⟨z,t⟩,(mem_filter.mp m).2 z⟩⟩
  let U := (routes T S).filter seen
  let cell := fun z : ↥S => U.filter fun a => a z=i
  have split : ∑ a∈U,toll R a = ∑ z : ↥S,∑ a∈cell z,toll R a := by
    unfold cell
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a h => ?_
    obtain ⟨z,m⟩ := (mem_filter.mp h).2
    rw [sum_eq_single_of_mem z (mem_univ z) (fun j _ e => if_neg (fun p => e
      (a.injective (p.trans m.symm)))),if_pos m]
  rw [split,←sum_attach S]
  change _ ≤ ∑ z : ↥S,R i z.val * ∑ a∈routes (T.erase i) (S.erase z.val),toll R a
  refine sum_le_sum fun z _ => ?_
  have inj : Set.InjOn (fun a => restrict a z.val) (cell z : Set (↥S ↪ Fin n)) := by
    intro a ha b hb m
    apply Function.Embedding.ext
    intro t
    by_cases e : t=z
    · subst t
      exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact congrArg (fun f : ↥(S.erase z.val) ↪ Fin n => f (⟨t.val,mem_erase.mpr ⟨fun p => e (Subtype.ext p),t.property⟩⟩)) m
  have sub : (cell z).image (fun a => restrict a z.val) ⊆ routes (T.erase i) (S.erase z.val) := by
    intro q h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    obtain ⟨l,e⟩ := mem_filter.mp m
    have v := (mem_filter.mp (mem_filter.mp l).1).2
    refine mem_filter.mpr ⟨mem_univ _,fun t => mem_erase.mpr ⟨?_,v _⟩⟩
    exact fun p => (mem_erase.mp t.property).1
      (congrArg (fun x : ↥S => x.val) (a.injective (p.trans e.symm)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => non a)) (pos i z.val))
  rw [sum_image inj,mul_sum]
  exact le_of_eq (sum_congr rfl fun a h => by rw [drop R a z,(mem_filter.mp h).2])
#print axioms consume
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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


namespace SheetMass
variable {S : Finset Spot}

theorem charges (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ)
    (H : Family n) (R : Fin n → Spot → ℚ) (a : ↥S ↪ Fin n)
    (m : ∀ i,∀ z∈S,rateTest f k t g H i z (R i z)) :
    probability (history (held k f t g H (schedule a))) ≤ probability (history H)*toll R a := by
  let W := univ.map a
  let P := fun i x => ∀ z,schedule a i=some z → matched f k t g z x
  let v := fun i => match schedule a i with
    | some z => R i z
    | none => 0
  have paid (z : ↥S) : schedule a (a z)=some z.val := (scheduleIff a _ _).mpr ⟨z,rfl,rfl⟩
  have eq : ∏ i∈W,v i=toll R a := by
    unfold W toll
    rw [prod_map]
    exact prod_congr rfl fun z _ => by simp [v,paid]
  rw [←eq]
  refine le_trans ?_ (historyHit W W (Subset.refl _) H P v ?_)
  · refine probMono fun b h => ⟨fun i => (h i).1,?_⟩
    intro i m
    simp only [liveSet,mem_filter]
    exact ⟨m,(h i).2⟩
  intro i h
  obtain ⟨z,_,rfl⟩ := mem_map.mp h
  simp only [v,paid]
  exact (probMono (fun x u => ⟨u.1,u.2 _ (paid z)⟩)).trans (m _ _ z.property)

theorem join (R : Fin n → Spot → ℚ) (pos : ∀ i z,0≤R i z)
    (ys : List (Fin n)) (T : Finset (Fin n)) (F : Finset (Fin n)) (rem : T\ys.toFinset=F)
    (D : Finset Spot) (W : Fin n → Spot → ℚ) (seen : ∀ i∈ys,R i=W i)
    (freshR : ∀ i∈F,∀ z,R i z=1/2048) (o A : ℚ)
    (bound : ∀ j≤D.card,(F.card.descFactorial j:ℚ)*(1/2048:ℚ)^j≤A*o^j)
    (h : S⊆D) :
    all R T S ≤ A * Extra.roll o W ys S := by
  induction ys generalizing T S with
  | nil =>
    simp only [List.toFinset_nil,sdiff_empty] at rem
    subst T
    rw [Extra.roll]
    exact (fresh R S (T:=F) (fun i m z _ => freshR i m z)).trans (bound _ (card_le_card h))
  | cons i ys ih =>
    have e : T.erase i\ys.toFinset=F := by
      rw [←rem]
      ext x
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    have p := fun j (m : j∈ys) => seen j (List.mem_cons_of_mem _ m)
    rw [Extra.roll,mul_add,mul_sum]
    refine (consume pos i T S).trans (add_le_add (ih _ e p h) (sum_le_sum fun z _ => ?_))
    rw [mul_left_comm A (W i z),←seen i (List.mem_cons_self ..)]
    exact mul_le_mul_of_nonneg_left (ih _ e p ((erase_subset z _).trans h)) (pos _ _)
#print axioms join
end SheetMass

namespace Plan
variable {j : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def aliasR (i : Fin n) := reused xs (y+d.w.offset) i
def rateR (i : Fin n) (z : Spot) := if i∈names xs then d.aliasR i z else 1/2048
def prior := probability d.target * probability (history (markedHistory d.A xs k r j))

theorem feeR (z : Spot) (h : z∈slotsHere d.w.width d.w.depth) (a : Fin n) :
    rateTest d.frame k (j+12) d.w.width (markedHistory d.A xs k r j) a z (d.rateR a z) := by
  by_cases e : a∈names xs
  · rw [rateR,if_pos e]
    exact tested d.pattern d.early d.w d.vis a e z h
  rw [rateR,if_neg e]
  have b := (slotsMem _).mp h
  have t := d.w.time
  exact freshRate (releaseFresh d.vis e) (by omega)

def uniformBudget (o A : ℚ) := ∀ j≤(slotsHere d.w.width d.w.depth).card,
  ((unused xs).card.descFactorial j:ℚ)*(1/2048:ℚ)^j≤A*o^j

theorem massBound (sub : s⊆slotsHere d.w.width d.w.depth)
    {o A : ℚ} (h : d.uniformBudget o A) :
    d.mass s ≤ d.prior * A * Extra.roll o d.aliasR (names xs) s := by
  have fresh (i : Fin n) (m : i∈unused xs) (z : Spot) : d.rateR i z=1/2048 :=
    if_neg fun t => (mem_sdiff.mp m).2 (List.mem_toFinset.mpr t)
  have pos (i z) : 0≤d.rateR i z := by
    unfold rateR
    split
    · exact followNN _ _ _ _
    norm_num
  have q := SheetMass.join d.rateR pos (names xs) univ (unused xs) rfl _
    d.aliasR (fun i v => funext fun _ => if_pos v) fresh o A h sub
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (mul_nonneg (probNN _) (probNN _)))
  simp only [SheetMass.all,SheetMass.routes,mem_univ,implies_true,filter_true,mul_sum,mass]
  refine sum_le_sum fun a _ => ?_
  rw [prior,mul_assoc,baseMass]
  exact mul_le_mul_of_nonneg_left (SheetMass.charges _ _ _ _ _ _ a
    (fun i z h => d.feeR z (sub h) i)) (probNN _)
#print axioms massBound
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

