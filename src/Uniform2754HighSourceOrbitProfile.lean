import Uniform2754HighSourceOrbitDualRim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

section
open Finset Contacts Batch Deck
set_option maxHeartbeats 3300000
section
open Finset Contacts Batch
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 19000
section
variable {n : ℕ} (S : Finset (Fin n)) (P : Test)
def survivors (b : Bucket n) := univ.filter fun j => P (b j)

def chooseSide (hot cold : Ticket → ℚ) (j : Fin n) := if j ∈ S then hot else cold

def guarded (f : Test) (w : Ticket → ℚ) (x : Ticket) := w x * Masks.ind (¬f x)

def refineCount (n k : ℕ) : List Test → (Ticket → ℚ) → (Ticket → ℚ) → ℚ
  | [],hot,cold => (avg hot)^k*(avg cold)^(n-k)
  | f::L,hot,cold => refineCount n k L hot cold-refineCount n k L (guarded f hot) (guarded f cold)

theorem twoKinds (L : List Test) (hot cold : Ticket → ℚ) :
    cost L (chooseSide S hot cold)=refineCount n S.card L hot cold := by
  induction L generalizing hot cold with
  | nil =>
    rw [cost,refineCount,←prod_mul_prod_compl S]
    have a : (∏ j ∈ S,avg (chooseSide S hot cold j))=(avg hot)^S.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [chooseSide,h]
    have b : (∏ j ∈ Sᶜ,avg (chooseSide S hot cold j))=(avg cold)^(Sᶜ.card) := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [chooseSide,mem_compl.mp h]
    rw [a,b,card_compl,Fintype.card_fin]
  | cons f L ih =>
    have eq : mask f (chooseSide S hot cold) =
        chooseSide S (guarded f hot) (guarded f cold) := by
      funext j z
      by_cases h : j∈S <;> simp [chooseSide,mask,guarded,h]
    rw [cost,refineCount,eq,ih,ih]

def yes (x : Ticket) := Masks.ind (P x)
def no (x : Ticket) := Masks.ind (¬P x)

theorem indicator (b : Bucket n) :
    Masks.ind (survivors P b=S) = ∏ j,chooseSide S (yes P) (no P) j (b j) := by
  by_cases h : survivors P b=S
  · rw [show Masks.ind (survivors P b=S)=1 from if_pos h]
    symm
    apply prod_eq_one
    intro j _
    rw [←h]
    by_cases a : P (b j) <;> simp [chooseSide,yes,no,survivors,Masks.ind,a]
  rw [show Masks.ind (survivors P b=S)=0 from if_neg h]
  by_contra z
  apply h
  ext j
  simp only [survivors,mem_filter,mem_univ,true_and]
  by_cases p : P (b j) <;> by_cases m : j∈S
  · exact iff_of_true p m
  · exact False.elim (z (prod_eq_zero (mem_univ j) (by simp [chooseSide,m,no,Masks.ind,p])).symm)
  · exact False.elim (z (prod_eq_zero (mem_univ j) (by simp [chooseSide,m,yes,Masks.ind,p])).symm)
  exact iff_of_false p m

theorem byCount (L : List Test) (n c : ℕ) :
    avg (fun b : Bucket n => Masks.ind (passed L b)*Masks.ind ((survivors P b).card=c)) =
      n.choose c * refineCount n c L (yes P) (no P) := by
  let A := (univ : Finset (Fin n)).powersetCard c
  have eq (b : Bucket n) : Masks.ind ((survivors P b).card=c)=
      ∑ s ∈ A,Masks.ind (survivors P b=s) := by
    by_cases h : (survivors P b).card=c
    · have m : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) m]
      · simp [Masks.ind,h]
      intro s _ ne
      exact if_neg (Ne.symm ne)
    rw [sum_eq_zero]
    · exact if_neg h
    intro s t
    exact if_neg (show survivors P b≠s from fun q => h ((congrArg Finset.card q).trans (mem_powersetCard.mp t).2))
  simp_rw [eq,mul_sum,indicator]
  rw [avgFinite]
  have e : ∀ s ∈ A,avg (fun b : Bucket n => Masks.ind (passed L b)*
      ∏ j,chooseSide s (yes P) (no P) j (b j))=refineCount n c L (yes P) (no P) := by
    intro s m
    rw [calculate,twoKinds,(mem_powersetCard.mp m).2]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  simp [A,card_powersetCard]

theorem firstByCount (k : Fin 3) (y : Ticket) (i : ℕ) (hi : i<44) (n c : ℕ) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      Masks.ind ((survivors P b).card=c)) =
      n.choose c * (refineCount n c (allTests k y i) (yes P) (no P) -
        refineCount n c (allTests k y (i+1)) (yes P) (no P)) := by
  simp_rw [firstDiff k y _ i hi,sub_mul]
  rw [mul_sub,←byCount,←byCount]
  unfold avg
  rw [sum_sub_distrib,sub_div]
end

variable {n : ℕ} (S T : Finset (Fin n))
def threeSides (hot cold active : Ticket → ℚ) (j : Fin n) :=
  if j ∈ S then hot else if j ∈ T then active else cold

def threeTerms (n c m : ℕ) : List Test → (Ticket → ℚ) → (Ticket → ℚ) → (Ticket → ℚ) → ℚ
  | [],a,b,d => (avg a)^c*((avg b)^(n-c-m)*(avg d)^m)
  | f::L,a,b,d => threeTerms n c m L a b d -
      threeTerms n c m L (guarded f a) (guarded f b) (guarded f d)

theorem threeKinds (d : T ⊆ Sᶜ) (L : List Test) (a b m : Ticket → ℚ) :
    cost L (threeSides S T a b m)=threeTerms n S.card T.card L a b m := by
  induction L generalizing a b m with
  | nil =>
    rw [cost,threeTerms,←prod_mul_prod_compl S,←prod_sdiff d]
    have x : (∏ j ∈ S,avg (threeSides S T a b m j))=(avg a)^S.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [threeSides,h]
    have y : (∏ j ∈ Sᶜ \ T,avg (threeSides S T a b m j))=(avg b)^(Sᶜ \ T).card := by
      rw [←prod_const]
      apply prod_congr rfl
      intro j h
      obtain ⟨u,v⟩ := mem_sdiff.mp h
      simp [threeSides,mem_compl.mp u,v]
    have z : (∏ j ∈ T,avg (threeSides S T a b m j))=(avg m)^T.card := by
      rw [←prod_const]
      exact prod_congr rfl fun j h => by simp [threeSides,mem_compl.mp (d h),h]
    rw [x,y,z,card_sdiff_of_subset d,card_compl,Fintype.card_fin]
  | cons f L ih =>
    have eq : mask f (threeSides S T a b m) =
        threeSides S T (guarded f a) (guarded f b) (guarded f m) := by
      funext j z
      unfold mask threeSides guarded
      split_ifs <;> rfl
    rw [cost,threeTerms,eq,ih,ih]

variable (P : Test) (Q : Ticket → ℚ)
theorem multiple (d : T ⊆ Sᶜ) (b : Bucket n) :
    Masks.ind (survivors P b=S)*(∏ j ∈ T,Q (b j)) =
    ∏ j,threeSides S T (yes P) (no P) (fun a => no P a * Q a) j (b j) := by
  have q : (∏ j ∈ T,Q (b j))=(∏ j,if j∈T then Q (b j) else 1) := by
    rw [←prod_subset (subset_univ T)
      (f:=fun j => if j∈T then Q (b j) else 1) (by intro j _ h;exact if_neg h)]
    exact prod_congr rfl fun j h => by rw [if_pos h]
  rw [indicator,q,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j∈T
  · simp [threeSides,chooseSide,h,mem_compl.mp (d h)]
  simp [threeSides,chooseSide,h]

def weightedCount (c m : ℕ) (b : Bucket n) :=
  Masks.ind ((survivors P b).card=c) * m.factorial *
    ∑ T ∈ ((survivors P b)ᶜ).powersetCard m,∏ j ∈ T,Q (b j)

def occupiedCost (c m : ℕ) (L : List Test) (b : Bucket n) :=
  Masks.ind (passed L b)*weightedCount P Q c m b

theorem aggregate (n c m : ℕ) (L : List Test) :
    avg (occupiedCost (n:=n) P Q c m L)=
      n.choose c * ((n-c).descFactorial m:ℚ) *
        threeTerms n c m L (yes P) (no P) (fun a => no P a * Q a) := by
  let A := (univ : Finset (Fin n)).powersetCard c
  let W := fun (S T : Finset (Fin n)) (b : Bucket n) =>
    Masks.ind (passed L b)*(Masks.ind (survivors P b=S)*(∏ j ∈ T,Q (b j)))
  have eq (b : Bucket n) : occupiedCost P Q c m L b =
      (m.factorial:ℚ)*∑ S ∈ A,∑ T ∈ (Sᶜ).powersetCard m,W S T b := by
    by_cases h : (survivors P b).card=c
    · have g : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) g]
      · simp only [W,occupiedCost,weightedCount,Masks.ind,if_pos h,if_true,one_mul,←mul_sum]
        ring
      intro s _ ns
      exact sum_eq_zero fun T _ => by simp [W,Masks.ind,Ne.symm ns]
    have g : ∀ s ∈ A,survivors P b≠s := by
      intro s u e
      exact h ((congrArg Finset.card e).trans (mem_powersetCard.mp u).2)
    rw [sum_eq_zero (fun s u => sum_eq_zero fun T _ => by simp [W,Masks.ind,g s u])]
    simp [occupiedCost,weightedCount,Masks.ind,h]
  let z := threeTerms n c m L (yes P) (no P) (fun a => no P a * Q a)
  have a : ∀ S ∈ A,avg (fun b => ∑ T ∈ (Sᶜ).powersetCard m,W S T b) =
      (n-c).choose m * z := by
    intro s hs
    have u := (mem_powersetCard.mp hs).2
    rw [avgFinite]
    have each : ∀ T ∈ (sᶜ).powersetCard m,avg (W s T) = z := by
      intro t ht
      obtain ⟨l,v⟩ := mem_powersetCard.mp ht
      unfold W z
      simp_rw [multiple s t P Q l]
      rw [calculate,threeKinds s t l,u,v]
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul,card_powersetCard,card_compl,
      Fintype.card_fin,u]
  rw [show occupiedCost (n:=n) P Q c m L = _ from funext eq,avgMultiple,avgFinite,
    sum_congr rfl a,sum_const,nsmul_eq_mul]
  unfold A z
  rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  ring
end

variable (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket) (P : Test) (Q : Ticket → ℚ)

def billAt (n c m : ℕ) :=
  (n.choose c:ℚ) * ((n-c).descFactorial m:ℚ) *
    (threeTerms n c m (allTests k y i) (yes P) (no P) (fun a => no P a*Q a) -
      threeTerms n c m (allTests k y (i+1)) (yes P) (no P) (fun a => no P a*Q a))

include hi in
theorem invoice (n c m : ℕ) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      weightedCount P Q c m b) = billAt k i y P Q n c m := by
  unfold billAt
  rw [mul_sub,←aggregate,←aggregate]
  unfold avg occupiedCost
  simp_rw [firstDiff k y _ i hi,sub_mul]
  rw [sum_sub_distrib,sub_div]

theorem markerRate (early : i<8) : threeRate k i = (1:ℚ)/2048 := by
  unfold threeRate degreeScale
  rw [max_eq_right (by omega : i+1≤11)]
  fin_cases k <;> decide +kernel

def prefixAmount (n c f : ℕ) :=
  (n.descFactorial 3:ℚ) * ((1:ℚ)/2048)^3 * billAt k i y P Q (n-3) c f

include hi in
theorem paidByCount (early : i<8) (n c f : ℕ)
    (F : Bucket (n-3) → Ticket → ℚ) (price : ℚ)
    (localFee : ∀ r,priorFirst (n:=n) k i y r →
       avg (F r) ≤ price * weightedCount P Q c f r) :
    (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 *
      avg (fun r => Masks.ind (priorFirst (n:=n) k i y r)*avg (F r))) ≤
    prefixAmount k i y P Q n c f * price := by
  unfold prefixAmount
  rw [markerRate k i early,←invoice k i hi y P Q (n-3) c f,mul_assoc,mul_assoc, mul_comm _ price,
    ←avgMultiple price]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avgMono
  intro r
  by_cases z : priorFirst (n:=n) k i y r
  · have d := localFee r z
    unfold priorFirst at z ⊢
    simpa only [Masks.ind,if_pos z,one_mul] using d
  simp only [priorFirst] at z ⊢
  simp [Masks.ind,z]

variable {n : ℕ} (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

include hi in
theorem posted (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        avg (fun z => F z a d s e g j r) ≤
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) r) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply residualBudget
  intro a d h s e m g j live
  dsimp only
  constructor
  · unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro r _
    apply mul_nonneg
    · unfold Masks.ind
      split <;> norm_num
    exact div_nonneg (sum_nonneg fun z _ => nn z a d s e g j r) (by positivity)
  rw [mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  exact paidByCount k i hi y P Q early n c (a+u.extra)
    (fun r z => F z a d s e g j r) _ (duty a d h s e m g j live)
end

variable {n : ℕ}

def reroll (a b : Bucket n) : Bucket n := fun j => refillTail 7 2 (a j) (b j)

theorem firstEight (x z : Ticket) : known 8 2 (refillTail 7 2 x z) x := by
  have w := preservedTail 7 2 x z
  refine ⟨w.1,?_,w.2.2⟩
  intro j lt
  by_cases h : j=(7:Fin 46)
  · subst j
    exact edge 7 2 x z
  exact w.2.1 j (by omega)

theorem initialDigits {x z : Ticket} (h : known 8 2 x z) (d : ℕ) (h0 : d<8) :
    Event.digits x d=Event.digits z d := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have e : (Paths.splitRanks x.2).1 ⟨d/4,u⟩=(Paths.splitRanks z.2).1 ⟨d/4,u⟩ :=
      h.2.2 ⟨d/4,u⟩ (show d/4<2 by omega)
    rw [e]
  rfl

def swapEight (n : ℕ) : Equiv.Perm (Bucket n × Bucket n) :=
  Function.Involutive.toPerm (fun w => (reroll w.1 w.2,reroll w.2 w.1))
    (fun w => Prod.ext (funext fun j => returnTail 7 2 (w.1 j) (w.2 j))
      (funext fun j => returnTail 7 2 (w.2 j) (w.1 j)))

variable (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket)
theorem fixedEither (a b : Bucket n) (j : ℕ) (h : j<8) :
    eitherHere k y (reroll a b) j=eitherHere k y a j := by
  have l : ∀ u,known 8 2 (reroll a b u) (a u) := fun u => firstEight _ _
  have eq : ∀ u,(Event.path k (reroll a b u)).site (j+1)=(Event.path k (a u)).site (j+1) :=
    fun u => knownSite k (l u) _ (by omega)
  have ss : ∀ u,Sibling (Event.path k (reroll a b u)) j=Sibling (Event.path k (a u)) j :=
    fun u => knownSibling k (l u) _ h
  have direct : directHere k y (reroll a b) j=directHere k y a j := by
    simp only [←sendEq]
    simp only [send,eq,ss,fun u => initialDigits (l u) j h]
  unfold eitherHere
  simp only [direct,Immediate,Event.tapes,eq]

theorem firstKept (early : i<8) (a b : Bucket (n-3)) :
    priorFirst (n:=n) k i y (reroll a b)=priorFirst (n:=n) k i y a := by
  have e (z : Bucket (n-3)) :
      priorFirst (n:=n) k i y z ↔ ¬eitherHere k y z i ∧ ∀ t < i,eitherHere k y z t := by
    unfold priorFirst First eitherHere directHere
    have : i<44 := by omega
    tauto
  apply propext
  rw [e,e,fixedEither k y a b i early]
  exact and_congr_right fun _ => forall_congr' fun t => forall_congr' fun ht =>
    (fixedEither k y a b t (by omega)).to_iff

theorem freshAverage (early : i<8) (F : Bucket (n-3) → ℚ) :
    avg (fun a => Masks.ind (priorFirst (n:=n) k i y a)*avg (fun b => F (reroll a b))) =
    avg (fun a => Masks.ind (priorFirst (n:=n) k i y a)*F a) := by
  have e := sameAvg (swapEight (n-3)) (fun z => Masks.ind (priorFirst (n:=n) k i y z.1)*F z.1)
  change avg (fun z : Bucket (n-3) × Bucket (n-3) =>
    Masks.ind (priorFirst (n:=n) k i y (reroll z.1 z.2))*F (reroll z.1 z.2)) = _ at e
  rw [avgProd,avgProd] at e
  simp only [firstKept k i y early,avgMultiple,avgConst] at e
  exact e

variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

include hi in
theorem freshBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        avg (fun b => avg (fun z => F z a d s e g j (reroll r b))) ≤
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) r) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  apply residualBudget
  intro a d h s e m g j live
  dsimp only
  constructor
  · unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro r _
    apply mul_nonneg
    · unfold Masks.ind
      split <;> norm_num
    exact div_nonneg (sum_nonneg fun z _ => nn z a d s e g j r) (by positivity)
  rw [←freshAverage k i y early,mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  have bnd := paidByCount k i hi y P Q early n c (a+u.extra)
    (fun r _ => avg (fun b => avg (fun z => F z a d s e g j (reroll r b))))
    (dated u a d * (C a d s e).w j) (fun r hr => by rw [avgConst];exact duty a d h s e m g j live r hr)
  simpa only [avgConst] using bnd
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket)

/-- The per-ticket contributions to the prefix clauses. Only i+1 times matter. -/
def signature (x : Ticket) (t : Fin (i+1)) :=
  (decide (send k y t.val x),decide (childHit k y t.val false x),decide (childHit k y t.val true x))

theorem keepTest {x z : Ticket} (a : signature k i y x=signature k i y z)
    (t : ℕ) (le : t ≤ i) (f : Test) (m : f ∈ tests k y t) : f x ↔ f z := by
  have q := congrFun a ⟨t,by omega⟩
  simp only [signature,Prod.mk.injEq,decide_eq_decide] at q
  unfold tests at m
  split at m
  · simp only [List.mem_singleton] at m
    exact m.symm ▸ q.1
  simp at m
  rcases m with rfl|rfl
  · exact q.2.1
  exact q.2.2

theorem keepPass {a b : Bucket n} (h : ∀ j,signature k i y (a j)=signature k i y (b j))
    (t : ℕ) (le : t ≤ i+1) :
    passed (allTests k y t) a ↔ passed (allTests k y t) b := by
  unfold passed
  refine forall_congr' fun f => forall_congr' fun m => exists_congr fun j => ?_
  obtain ⟨u,l,w⟩ := List.mem_flatMap.mp m
  have p := List.mem_range.mp l
  exact keepTest k i y (h j) u (by omega) f w

theorem invariant {a b : Bucket (n-3)} (hi : i<44)
    (h : ∀ j,signature k i y (a j)=signature k i y (b j)) :
    Masks.ind (priorFirst (n:=n) k i y a)=Masks.ind (priorFirst (n:=n) k i y b) := by
  unfold priorFirst
  rw [firstDiff k y a i hi,firstDiff k y b i hi,
    propext (keepPass k i y h i (by omega)),propext (keepPass k i y h (i+1) le_rfl)]

abbrev Key (i : ℕ) := Fin (i+1) → Bool × Bool × Bool
def profile (b : Bucket n) := signature k i y ∘ b
def group (x : Fin n → Key i) := univ.filter fun b : Bucket n => profile k i y b=x
def sectionCost (x : Fin n → Key i) (F : Bucket n → ℚ) :=
  ∑ b ∈ group k i y x,F b

theorem sectionProduct (x : Fin n → Key i) (W : Fin n → Ticket → ℚ) :
    sectionCost k i y x (fun b => ∏ j,W j (b j)) =
      ∏ j,∑ a : Ticket,if signature k i y a=x j then W j a else 0 := by
  unfold sectionCost group
  rw [sum_filter,Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : profile k i y b=x
  · rw [if_pos h]
    exact prod_congr rfl fun j _ => (if_pos (show signature k i y (b j)=x j from congrFun h j)).symm
  rw [if_neg h]
  obtain ⟨j,ne⟩ := Function.ne_iff.mp h
  symm
  apply prod_eq_zero (mem_univ j)
  exact if_neg ne

theorem sectionBound (hi : i<44) (F G : Bucket (n-3) → ℚ)
    (each : ∀ a,priorFirst (n:=n) k i y a →
       sectionCost k i y (profile k i y a) F ≤ sectionCost k i y (profile k i y a) G) :
    avg (fun b => Masks.ind (priorFirst (n:=n) k i y b)*F b) ≤
    avg (fun b => Masks.ind (priorFirst (n:=n) k i y b)*G b) := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  have d : ∀ a ∈ (univ : Finset (Bucket (n-3))),profile k i y a ∈ univ.image (profile k i y) :=
    fun a m => mem_image_of_mem _ m
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  apply sum_le_sum
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  have fix (f : Bucket (n-3) → ℚ) :
      (∑ b ∈ group k i y (profile k i y a),Masks.ind (priorFirst (n:=n) k i y b)*f b)=
        Masks.ind (priorFirst (n:=n) k i y a)*sectionCost k i y (profile k i y a) f := by
    unfold sectionCost
    rw [mul_sum]
    exact sum_congr rfl fun b m => congrArg (· * f b)
      (invariant k i y hi fun j => congrFun (mem_filter.mp m).2 j)
  change (∑ b ∈ group k i y (profile k i y a),_ ) ≤ (∑ b ∈ group k i y (profile k i y a),_ )
  rw [fix F,fix G]
  by_cases m : priorFirst (n:=n) k i y a
  · simpa [Masks.ind,m] using each a m
  simp [Masks.ind,m]


variable (P : Test) (Q : Ticket → ℚ) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u)
    (F : Ticket → Demands u C (n-3))

theorem groupedBudget (early : i<8) (x : Bucket 3) (c : ℕ)
    (nn : ∀ z a d s e g j r,0 ≤ F z a d s e g j r)
    (duty : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      ∀ r,priorFirst (n:=n) k i y r →
        sectionCost k i y (profile k i y r) (fun b => avg (fun z => F z a d s e g j b)) ≤
        sectionCost k i y (profile k i y r) (fun b =>
          (dated u a d * (C a d s e).w j)*weightedCount P Q c (a+u.extra) b)) :
    prefixBill k i y u (prefixAmount k i y P Q n c) C
      (blend k i y u C (remainderBill (n:=n) k i y u C F)) x := by
  have hi : i<44 := by omega
  apply residualBudget
  intro a d h s e m g j live
  dsimp only
  constructor
  · unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro r _
    apply mul_nonneg
    · unfold Masks.ind
      split <;> norm_num
    exact div_nonneg (sum_nonneg fun z _ => nn z a d s e g j r) (by positivity)
  rw [mul_assoc (prefixAmount _ _ _ _ _ _ _ _)]
  let W := fun r => (dated u a d * (C a d s e).w j)*weightedCount (n:=n-3) P Q c (a+u.extra) r
  have z := sectionBound (n:=n) k i y hi (fun b => avg (fun z => F z a d s e g j b))
    W (duty a d h s e m g j live)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (by rw [markerRate k i early];positivity :
    0 ≤ threeRate k i ^ 3)) (by positivity : 0 ≤ (n.descFactorial 3:ℚ))) ?_
  have endFee := paidByCount k i hi y P Q early n c (a+u.extra) (fun r _ => W r)
    (dated u a d * (C a d s e).w j) (fun r _ => by rw [avgConst])
  simpa only [avgConst] using endFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
