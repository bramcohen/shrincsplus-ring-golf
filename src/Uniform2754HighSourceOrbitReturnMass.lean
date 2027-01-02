import Uniform2754HighSourceOrbitArea
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
section
section
def succSite (u : Site) : Site := ⟨(u.val+1)%2049,Nat.mod_lt _ (by decide)⟩
theorem cycleInj : Function.Injective succSite := by
  intro u v e
  have h := congrArg Fin.val e
  change (u.val+1)%2049=(v.val+1)%2049 at h
  exact Fin.ext (by omega)
def residue (y : Site) (j : ℕ) (u : Site) :=
  (((y.val:ℤ)-((u.val * 2^j : ℕ):ℤ))%2049).toNat
theorem residueBound (y : Site) (j : ℕ) (u : Site) : residue y j u ≤ 2048 := by
  unfold residue
  omega

theorem residueStep (y : Site) (j : ℕ) (u : Site) :
    (residue y j (succSite u)+2^j)%2049=residue y j u := by
  have e : ((succSite u).val * 2^j)%2049 = (u.val * 2^j + 2^j)%2049 := by
    unfold succSite
    dsimp only
    rw [Nat.mod_mul_mod,Nat.add_mul,one_mul]
  have h := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_coe,Int.natCast_emod] at h
  rw [Int.natCast_add] at h
  unfold residue
  omega

theorem wrap {A : Finset Site} {j : ℕ} {y u : Site} (l : j ≤ 11)
    (hit : u ∈ (hits A j y).image Prod.fst) :
    2049+residue y j u ≤ residue y j (succSite u)+2^j := by
  obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp hit
  obtain ⟨g,r⟩ := mem_filter.mp hx
  have v := congrArg Fin.val r
  change (x.val * 2^j+b)%2049=y.val at v
  have bnd : b < 2^j := mem_range.mp (mem_product.mp g).2
  have m : 2^j ≤ 2048 := Nat.pow_le_pow_right (by decide : 0<2) l
  have key := congrArg Int.ofNat v
  simp only [Int.ofNat_eq_coe,Int.natCast_emod,Int.natCast_add] at key
  have eq : residue y j x=b := by unfold residue;omega
  have w := residueStep y j x
  dsimp only
  omega
#print axioms wrap
end

def exits (A : Finset Site) := A.image succSite \ A
def width (m q r i : ℕ) :=
    min (min m (2^i)) ((2^i*(m+q)+2048*r)/2049)

theorem outgoing (A : Finset Site) (j : ℕ) (y : Site) :
    (∑ u∈A,residue y j (succSite u)) ≤
    (∑ u∈A,residue y j u)+2048*(exits A).card := by
  rw [←sum_image cycleInj.injOn]
  have sub : A.image succSite ⊆ A ∪ exits A := by
    intro i hi
    by_cases m : i∈A
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,m⟩)
  refine le_trans (sum_le_sum_of_subset sub) ?_
  rw [sum_union (show Disjoint A (exits A) by exact disjoint_sdiff_self_right)]
  have h := sum_le_sum (s:=exits A) (fun i _ => residueBound y j i)
  rw [sum_const,smul_eq_mul,mul_comm] at h
  exact Nat.add_le_add_left h _

theorem hitsLe {K A : Finset Site} (sub : K ⊆ A) (j : ℕ) (hj : j ≤ 11) (y : Site) :
    2049*(hits K j y).card ≤ 2^j*A.card+2048*(exits A).card := by
  let U := (hits K j y).image Prod.fst
  have inc : U ⊆ A := by
    intro x hx
    obtain ⟨p,m,rfl⟩ := mem_image.mp hx
    exact sub (mem_product.mp (mem_filter.mp m).1).1
  have one (u : Site) : (if u∈U then 2049 else 0)+residue y j u ≤
      residue y j (succSite u)+2^j := by
    split
    · exact wrap hj (by assumption)
    rw [zero_add,←residueStep y j u]
    exact Nat.mod_le _ _
  have h := sum_le_sum (s:=A) fun i _ => one i
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,
    show A.filter (fun u => u∈U)=U by ext i; simp [and_iff_right_of_imp (show i∈U → i∈A from fun m => inc m)],
    show U.card=(hits K j y).card from card_image_of_injOn (leftInj K j y hj),
    smul_eq_mul,smul_eq_mul,mul_comm _ 2049,mul_comm _ (2^j)] at h
  have a := outgoing A j y
  omega

theorem paid {K A : Finset Site} (sub : K ⊆ A) {q : ℕ} (price : A.card ≤ K.card+q)
    (i : ℕ) (hi : i≤11) (y : Site) :
    (hits K i y).card ≤ width K.card q (exits A).card i := by
  refine le_min (hitBound K i y hi) ?_
  rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
  exact (hitsLe sub i hi y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ price) _)
#print axioms paid
end

section
variable {H : Type} [Fintype H] (p : Tapes H)

def available (s : ℕ) := known p (s+1) ∪ univ.image (fun i => step (p.pos i s) (!(p.dir i s)))

theorem ordinary (s : ℕ) : known p (s+1) ⊆ available p s := subset_union_left

theorem cardinal {q : ℕ} (hq : Fintype.card H ≤ q) (s : ℕ) :
    (available p s).card ≤ (known p (s+1)).card + q := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  simpa using hq

theorem boundaries (A : Finset Site) :
    (exits A).card ≤ A.card ∧ (exits A).card + A.card ≤ 2049 := by
  refine ⟨(card_le_card sdiff_subset).trans card_image_le,?_⟩
  rw [←card_union_of_disjoint (show Disjoint (exits A) A from disjoint_sdiff_self_left)]
  exact (card_le_univ _).trans (Fintype.card_fin 2049).le

theorem nextStep (u : Site) : succSite (step u false) = step u true := by
  apply Fin.ext
  simp [step,succSite] <;> omega

theorem injStep : Function.Injective (fun u => step u true) := by
  intro u v e
  have m := childInjective (eqChild _ _ _ _ e)
  unfold Geometry.same at m
  exact Fin.ext (by omega)

theorem predecessor (s : ℕ) (hs : s < 46) :
    (known p s).card+(exits (available p s)).card ≤ (available p s).card := by
  let A := available p s
  have sub : (known p s).image (fun u => step u true) ⊆ A.image succSite ∩ A := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have j := (mem_filter.mp hu).2
    rw [show 46-s=46-(s+1)+1 by omega,Joined] at j
    have inc (b : Bool) : step u b ∈ A := by
      rcases j b with g|⟨i,g⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g⟩)
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,g⟩)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,inc false,nextStep _⟩,inc true⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ injStep] at h
  refine (Nat.add_le_add_right h (exits A).card).trans ?_
  rw [exits,add_comm,card_sdiff_add_card_inter]
  exact card_image_le
#print axioms predecessor
end

section
def counts (f : Site → ℕ) : ℕ → Site → ℕ
  | 0,x => f x
  | i+1,x => counts f i (step x false)+counts f i (step x true)

theorem counted (f : Site → ℕ) (b : Bool) (i : ℕ) (x : Site) :
    counts f i (step x b)+counts f i (step x (!b)) = counts f (i+1) x := by
  rw [counts]
  cases b <;> simp [add_comm]

theorem deckMap (A : Finset Site) (i : ℕ) :
    ((deck A i) ×ˢ (univ : Finset Bool)).image advance = deck A (i+1) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨⟨x,b⟩,m,rfl⟩ := mem_image.mp hy
    obtain ⟨a,z⟩ := mem_product.mp (mem_product.mp m).1
    have s : x.2 < 2^i := mem_range.mp z
    refine mem_product.mpr ⟨a,mem_range.mpr ?_⟩
    cases b <;> simp [advance,pow_succ] <;> omega
  rw [card_image_of_injective _ advanceInj]
  simp [deck,pow_succ,mul_assoc]

theorem countDeck (f : Site → ℕ) (A : Finset Site) (i h : ℕ) :
    (∑ d∈deck A i,counts f h (seek i d))=∑ d∈deck A (i+h),f (seek (i+h) d) := by
  induction h generalizing i with
  | zero => simp [counts]
  | succ h ih =>
    rw [show i+h.succ=i+1+h by omega,←ih (i+1),←deckMap,sum_image advanceInj.injOn,
      sum_product]
    apply sum_congr rfl
    intro d _
    rw [Fintype.sum_bool,nextSeek,nextSeek,counts,add_comm]

theorem countFrom (f : Site → ℕ) (A : Finset Site) (h : ℕ) :
    (∑ x∈A,counts f h x)=∑ d∈deck A h,f (seek h d) := by
  have w := countDeck f A 0 h
  have e (x : Site) : seek 0 (x,0)=x := by
    apply Fin.ext; simp [seek,Nat.mod_eq_of_lt x.isLt]
  unfold deck at w ⊢
  rw [sum_product] at w
  simpa [e] using w

def mark (E : Finset Site) (x : Site) : ℕ := if x∈E then 1 else 0

theorem countHits (A E : Finset Site) (h : ℕ) :
    (∑ x∈A,counts (mark E) h x)=(demand A h E).card := by
  rw [countFrom]
  simp [demand,mark]
theorem countAll (E : Finset Site) (h : ℕ) (x : Site) :
    counts (mark E) h x + counts (mark (univ \ E)) h x=2^h := by
  induction h generalizing x with
  | zero => by_cases a : x∈E <;> simp [counts,mark,a]
  | succ h ih =>
    rw [counts,counts,pow_succ]
    have a := ih (step x false)
    have b := ih (step x true)
    omega
#print axioms countHits
#print axioms countAll
end

private theorem arithLower (x y z : ℕ) (a : x  ≤  2049-z) (b : y+x=2^11) (c : z ≤ 2049) : z ≤ y+1 := by omega
theorem firstLower (h : ℕ) (he : h=11) (E : Finset Site) (x : Site) :
    E.card  ≤  counts (mark E) h x + 1 := by
  have e := countHits {x} (univ \ E) h
  rw [sum_singleton] at e
  have b := demandBound {x} h (univ \ E) (by omega)
  have w : (univ : Finset Site).card = 2049 := (card_univ.trans (Fintype.card_fin _))
  rw [card_sdiff_of_subset (subset_univ E),w,card_singleton,
    min_eq_left (by rw [he];decide : 1  ≤  (2:ℕ)^h),mul_one,←e] at b
  have m := countAll E h x
  rw [show (2:ℕ)^h = 2^11 by rw [he]] at m
  have u : E.card  ≤  2049 := (card_le_univ _).trans (Fintype.card_fin _).le
  exact arithLower _ _ _ b m u

theorem totalBound (K E : Finset Site) (h m : ℕ) (price : ∀ y,(hits K h y).card ≤ m) :
    (∑ x∈K,counts (mark E) h x)  ≤  E.card*m := by
  rw [countHits]
  have sub : demand K h E ⊆ E.biUnion (hits K h) := by
    intro d hd
    exact mem_biUnion.mpr ⟨_,(mem_filter.mp hd).2,mem_filter.mpr ⟨(mem_filter.mp hd).1,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=E) fun y _ => price y

theorem widthMono (m q r i : ℕ) : width m q r 1  ≤  width m q r (i+1) := by
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show 1  ≤  i+1 by omega)
  unfold width
  exact min_le_min (min_le_min le_rfl z) (Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ z) _))

def fuel (E : Finset Site) (K : Finset Site) (h : ℕ) :=
    ∑ x∈K,counts (mark (univ \ E)) h x
theorem fuelBound (K E : Finset Site) (h m : ℕ) (price : ∀ y,(hits K h y).card ≤ m) :
    K.card*2^h  ≤  fuel E K h + E.card*m := by
  have a := totalBound K E h m price
  have b := sum_congr (Eq.refl K) (fun i _ => countAll E h i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  unfold fuel
  omega
#print axioms firstLower
#print axioms widthMono
#print axioms fuelBound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic
