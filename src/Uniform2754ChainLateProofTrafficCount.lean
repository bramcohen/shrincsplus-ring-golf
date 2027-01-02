import Uniform2754ChainLateProofFactor
import Mathlib.Data.Fintype.Perm
import Uniform2754ChainLateProofFree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths
variable {B : Type} [Fintype B] [DecidableEq B]

def freq (g : Fin n → B) (v : B) := (univ.filter (fun i => g i = v)).card

def bins (n : ℕ) (B : Type) [Fintype B] [DecidableEq B] :=
  (univ : Finset (Fin n → B)).image freq

def classSize (n : ℕ) (h : B → ℕ) :=
  ((univ : Finset (Fin n → B)).filter (fun g => freq g = h)).card

def wordSum (k : Fin 3) (n j : ℕ) (x : Ticket) (code : Ticket → ℕ → B)
    (P : (B → ℕ) → ℚ) :=
  ∑ h ∈ bins n B, (classSize n h : ℚ) *
    (P h * ∏ v, avg (wordMultiplicity k x j code v) ^ h v)

theorem groupedWords (k : Fin 3) (n j : ℕ) (x : Ticket) (code : Ticket → ℕ → B)
    (P : (B → ℕ) → ℚ) :
    avg (fun y : Bucket n => ∑ r ∈ Fintype.piFinset (fun i => choicesAt k x (y i) j),
      P (freq (fun i => code (y i) (r i)))) = wordSum k n j x code P := by
  rw [wordAverage k x j code (fun g : Fin n → B => P (freq g))]
  let F := fun (h : B → ℕ) => P h * ∏ v, avg (wordMultiplicity k x j code v) ^ h v
  change (∑ g : Fin n → B, F (freq g)) = _
  have maps (g : Fin n → B) (m : g ∈ univ) : freq g ∈ bins n B := mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to maps (fun g => F (freq g))]
  apply sum_congr rfl
  intro h _
  refine Eq.trans (b:=∑ _g ∈ (univ : Finset (Fin n → B)).filter (fun g => freq g = h), F h) ?_ ?_
  · apply sum_congr rfl
    intro g m
    exact congrArg F (mem_filter.mp m).2
  · rw [sum_const,nsmul_eq_mul]
    rfl

theorem histogramCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ freeEnds k x y j p,
      freeCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  refine le_trans (localCensus k hn hj p) ?_
  unfold localBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  exact le_trans (sum_le_sum (upper x y))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => nn x _))
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {B : Type} [Fintype B] [DecidableEq B]

abbrev Fibre (g : Fin n → B) (v : B) := {i // g i = v}
abbrev Class (n : ℕ) (h : B → ℕ) := {g : Fin n → B // freq g = h}
abbrev Labelling (h : B → ℕ) (g : Fin n → B) := ∀ v : B, Fibre g v ≃ Fin (h v)

theorem fibreSize (g : Fin n → B) (v : B) :
    Fintype.card (Fibre g v) = freq g v := by
  exact Fintype.card_subtype _

def arrange (g : Fin n → B) (h : B → ℕ) (e : Labelling h g) :
    Fin n ≃ Σ v : B, Fin (h v) :=
  (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight e)

theorem arrangeInj (h : B → ℕ) :
    Function.Injective (fun a : Σ g : Class n h, Labelling h g.val => arrange a.1.val h a.2) := by
  rintro ⟨⟨g,hg⟩,e⟩ ⟨⟨f,hf⟩,d⟩ eq
  change arrange g h e = arrange f h d at eq
  have same : g=f := by
    funext i
    exact congrArg Sigma.fst (DFunLike.congr_fun eq i)
  subst f
  have sameE : e=d := by
    funext v
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    have z : (⟨g i,e (g i) ⟨i,rfl⟩⟩ : Σ v : B, Fin (h v)) =
        ⟨g i,d (g i) ⟨i,rfl⟩⟩ := DFunLike.congr_fun eq i
    exact eq_of_heq (Sigma.mk.inj z).2
  subst d
  rfl

theorem factorialBound (n : ℕ) (h : B → ℕ) (mem : h ∈ bins n B) :
    classSize n h * (∏ v, Nat.factorial (h v)) ≤ Nat.factorial n := by
  have nonempty (g : Class n h) (v : B) : Nonempty (Fibre g.val v ≃ Fin (h v)) := by
    apply Fintype.card_eq.mp
    rw [fibreSize,Fintype.card_fin,g.property]
  let e (g : Class n h) (v : B) := (nonempty g v).some
  have c (g : Class n h) : Fintype.card (Labelling h g.val) = ∏ v, Nat.factorial (h v) := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro v _
    rw [Fintype.card_equiv (e g v),fibreSize,g.property]
  have hcard : Fintype.card (Class n h) = classSize n h := Fintype.card_subtype _
  have bound := Fintype.card_le_of_injective _ (arrangeInj (n:=n) h)
  obtain ⟨g,_,hg⟩ := mem_image.mp mem
  rw [Fintype.card_sigma,Fintype.card_equiv (arrange g h (e ⟨g,hg⟩)),Fintype.card_fin] at bound
  simp only [c,sum_const,card_univ,hcard,smul_eq_mul] at bound
  exact bound
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {B : Type} [Fintype B] [DecidableEq B]

def multinomialWeight (n : ℕ) (h : B → ℕ) (rate : B → ℚ) :=
  (Nat.factorial n : ℚ) * ∏ v, rate v ^ h v / (Nat.factorial (h v) : ℚ)

theorem countPrice (n : ℕ) (h : B → ℕ) (m : h ∈ bins n B) (P : ℚ) (pos : 0 ≤ P)
    (a t : B → ℚ) (nn : ∀ v, 0 ≤ a v) (up : ∀ v, a v ≤ t v) :
    (classSize n h : ℚ) * (P * ∏ v, a v ^ h v) ≤ P * multinomialWeight n h t := by
  have fee : (classSize n h : ℚ) ≤ (Nat.factorial n : ℚ) /
      ∏ v, (Nat.factorial (h v) : ℚ) := by
    apply (le_div_iff₀ (prod_pos (fun v _ => by exact_mod_cast Nat.factorial_pos (h v)))).mpr
    have g := factorialBound n h m
    exact_mod_cast g
  unfold multinomialWeight
  rw [prod_div_distrib]
  have d : (classSize n h : ℚ) * (P * ∏ v, a v ^ h v) ≤
      ((Nat.factorial n : ℚ) / ∏ v, (Nat.factorial (h v) : ℚ)) * (P * ∏ v, t v ^ h v) :=
    mul_le_mul fee (mul_le_mul_of_nonneg_left
    (prod_le_prod (fun v _ => pow_nonneg (nn v) (h v))
      (fun v _ => pow_le_pow_left₀ (nn v) (up v) (h v))) pos)
      (mul_nonneg pos (prod_nonneg fun v _ => pow_nonneg (nn v) (h v)))
      ((Nat.cast_nonneg _).trans fee)
  exact d.trans_eq (by ring)

theorem multisetCensus (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ freeEnds k x y j p,
      freeCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (histogramCensus k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def ending (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) :=
  univ.filter fun l => r l = t+1 ∧ ¬together k x (y l) t

theorem needsLog {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ} {l : Fin n}
    {t : ℕ} (g : pathPlan k x y r a) (m : l ∈ ending k x y r t) :
    Logged a l (t+1) := by
  obtain ⟨e,ne⟩ := (mem_filter.mp m).2
  obtain ⟨le,_,c,_⟩ := g.1 l
  have eq : anchor a l = t+1 := by
    by_contra h
    exact ne (c t (by omega) (by omega))
  exact eq ▸ ((anchorSpec a l).1.resolve_left (by omega))

def directlyNamed (a : Schedule n j) (t : ℕ) : Finset (Fin n) :=
  if h : t < j then
    match a ⟨t,h⟩ with
    | .inl z => {z.1}
    | .inr _ => ∅
  else ∅

def pairNamed (a : Schedule n j) (t : ℕ) : Finset (Fin n) :=
  if h : 0 < t ∧ t-1 < j then
    match a ⟨t-1,h.2⟩ with
    | .inl _ => ∅
    | .inr p => univ.image p
  else ∅

theorem listed {a : Schedule n j} {l : Fin n} {s : ℕ} (e : Logged a l s) :
    l ∈ directlyNamed a (s-1) ∪ pairNamed a (s-1) := by
  cases e with
  | single t u obs =>
    apply mem_union_left
    simp [directlyNamed,t.isLt,obs]
  | double t p z obs own =>
    apply mem_union_right
    rw [show t.val+2-1=t.val+1 by omega]
    simp [pairNamed,t.isLt,obs]
    cases z <;> simp [own]

theorem endingSub {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (g : pathPlan k x y r a) (t : ℕ) :
    ending k x y r t ⊆ directlyNamed a t ∪ pairNamed a t := by
  intro l m
  exact listed (needsLog g m)

theorem prevNamed (a : Schedule n j) (b : Fin 11) (i : Fin 4) :
    (pairNamed a (4*b.val+i.val)).card ≤
      if i ∈ needMask (incomingPair a b) (doubles a b) then 2 else 0 := by
  have has (t : Fin j) (h : t.val+1=4*b.val+i.val) (p) (e : a t = .inr p) :
      i ∈ needMask (incomingPair a b) (doubles a b) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    split
    · rename_i z
      apply decide_eq_true
      exact ⟨by omega,t,by omega,p,e⟩
    · rename_i z
      have eq : 4*b.val+(i.val-1)=t.val := by omega
      refine mem_filter.mpr ⟨mem_univ _,?_,p,?_⟩
      · simp only;omega
      · exact (congrArg a (Fin.ext eq)).trans e
  unfold pairNamed
  split
  · rename_i h
    cases e : a ⟨4*b.val+i.val-1,h.2⟩ with
    | inl => simp
    | inr p =>
      rw [if_pos (has _ (by simp only;omega) p e)]
      exact card_image_le.trans (by simp)
  · simp
theorem nowNamed (a : Schedule n j) (b : Fin 11) (i : Fin 4) :
    (directlyNamed a (4*b.val+i.val)).card ≤
      if 4*b.val+i.val < j ∧ i ∉ doubles a b then 1 else 0 := by
  unfold directlyNamed
  split
  · rename_i h
    cases e : a ⟨4*b.val+i.val,h⟩ with
    | inl q =>
      have ne : i ∉ doubles a b := by
        intro hi
        obtain ⟨_,p,v⟩ := (mem_filter.mp hi).2
        rw [e] at v
        contradiction
      simp [h,ne]
    | inr => simp
  · simp

def capacity (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) (i : Fin 4) :=
  (if 4*b.val+i.val < j ∧ i ∉ d then 1 else 0) +
    (if i ∈ needMask u d then 2 else 0)

theorem endingBound {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) (i : Fin 4) :
    (ending k x y r (4*b.val+i.val)).card ≤ capacity j b u d i := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,rfl⟩ := mem_filter.mp m
  exact (card_le_card (endingSub g _)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (nowNamed a b i) (prevNamed a b i)))

def tightEdges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  (localEdges k x y j r b u).filter (fun d =>
    ∀ i : Fin 4, (ending k x y r (4*b.val+i.val)).card ≤ capacity j b u d i)

theorem tightTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    jointPrice k x y j r q ≤
      table (tightEdges k x y j r) (oneSlotCost j q) 0 false := by
  let V := table (tightEdges k x y j r) (oneSlotCost j q)
  apply twoState k x y j r q V (fun _ => le_rfl)
  intro b u
  refine le_trans ?_ (tableStep _ _ b u).ge
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edgeLocal hd⟩,endingBound hd⟩)
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nonnegTable _ _ (slotNN _ _) _ _))

theorem tableMono {A B : Fin 11 → Bool → Finset Mask} (sub : ∀ b u, A b u ⊆ B b u)
    (w : Fin 11 → Mask → ℚ) (nn : ∀ b d, 0 ≤ w b d) (b : ℕ) (u : Bool) :
    table A w b u ≤ table B w b u := by
  unfold table
  generalize 11-b = t
  have pos (m) (v) : 0 ≤ backwardTable B w m v := by
    induction m generalizing v with
    | zero => exact zero_le_one
    | succ m ih =>
      rw [backwardTable]
      exact sum_nonneg fun d _ => mul_nonneg (nn _ _) (ih _)
  induction t generalizing u with
  | zero => exact le_rfl
  | succ t ih =>
    rw [backwardTable,backwardTable]
    exact le_trans (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih _) (nn _ d))
      (sum_le_sum_of_subset_of_nonneg (sub _ _) (fun d _ _ => mul_nonneg (nn _ d) (pos _ _)))

theorem locallyTighter (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    table (tightEdges k x y j r) (oneSlotCost j q) 0 false ≤
      table (localEdges k x y j r) (oneSlotCost j q) 0 false :=
  tableMono (fun b u => filter_subset _ _) _ (slotNN j q) _ _
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def tightCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (tightEdges k x y j r) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem tightStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ tightCost k x y j p r ∧
      tightCost k x y j p r ≤ freeCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,tightCost,freeCost,dif_pos m,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact ⟨mul_le_mul_of_nonneg_left (tightTransfer _ _ _ _ _ _) pos,
    mul_le_mul_of_nonneg_left (locallyTighter _ _ _ _ _ _) pos⟩

variable {B : Type} [Fintype B] [DecidableEq B]

theorem tightHistogram (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      tightCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  refine le_trans (jointCensus k hn hj p).1 ?_
  unfold jointBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (supportByLabel k x y j p)
    (fun _ _ _ => nn x _))
  exact sum_le_sum fun r h => (tightStep h).1.trans (upper x y r h)

theorem tightMultiset (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      tightCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (tightHistogram k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

structure Traffic where
  active : ℕ
  single : Prop
  sibling : Prop
  pair : Bool → Prop
  stops : ℕ

def traffic (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) : Traffic where
  active := (univ.filter (fun l => t < r l)).card
  single := ∃ l, t < r l ∧ ∃ bit, directObservation (Event.path k x) (Event.path k (y l)) t bit
  sibling := ∃ l, t < r l ∧ (Event.path k (y l)).site (t+1) = Sibling (Event.path k x) t
  pair o := ∃ l, t < r l ∧ (Event.path k (y l)).site t =
    Reentry.pairSite ((Event.path k x).site t) ((Event.path k x).dir (t-1)) o
  stops := (ending k x y r t).card

def trafficOK (T : ℕ → Traffic) (j : ℕ) (b : Fin 11) (u : Bool) (d : Mask) :=
  (∀ i ∈ d, 4*b.val+i.val < j) ∧
  (∀ i : Fin 4, 4*b.val+i.val < j → i ∉ d → (T (4*b.val+i.val)).single) ∧
  (∀ i ∈ d, ¬ (T (4*b.val+i.val)).sibling) ∧
  (needMask u d).card * 2 ≤ (T (4*b.val)).active ∧
  (∀ i ∈ needMask u d, 0 < 4*b.val+i.val ∧ ∀ o, (T (4*b.val+i.val)).pair o) ∧
  (∀ i : Fin 4, (T (4*b.val+i.val)).stops ≤ capacity j b u d i)

def trafficEdges (T : ℕ → Traffic) (j : ℕ) (b : Fin 11) (u : Bool) :=
  univ.filter (trafficOK T j b u)

theorem trafficSandwich (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :
    edges k x y j r b u ⊆ trafficEdges (traffic k x y r) j b u ∧
    trafficEdges (traffic k x y r) j b u ⊆ tightEdges k x y j r b u := by
  constructor
  · intro d hd
    obtain ⟨lt,s,ban,count,dut⟩ := edgeLocal hd
    refine mem_filter.mpr ⟨mem_univ _,lt,s,?_,count,?_,endingBound hd⟩
    · rintro i hi ⟨l,h,e⟩
      exact ban i hi l h e
    · intro i hi
      refine ⟨(dut i hi).1,?_⟩
      obtain ⟨a,m,rfl⟩ := mem_image.mp hd
      obtain ⟨_,g,rfl⟩ := mem_filter.mp m
      exact livePair g b i hi
  · intro d hd
    obtain ⟨lt,s,ban,count,dut,c⟩ := (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt,s,?_,count,?_⟩,c⟩
    · exact fun i hi l h e => ban i hi ⟨l,h,e⟩
    · intro i hi
      refine ⟨(dut i hi).1,fun o => ?_⟩
      obtain ⟨l,_,e⟩ := (dut i hi).2 o
      exact ⟨l,e⟩
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

theorem trafficTransfer (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) :
    jointPrice k x y j r q ≤
      table (trafficEdges (traffic k x y r) j) (oneSlotCost j q) 0 false := by
  let V := table (trafficEdges (traffic k x y r) j) (oneSlotCost j q)
  apply twoState k x y j r q V (fun _ => le_rfl)
  intro b u
  refine le_trans ?_ (tableStep _ _ b u).ge
  exact sum_le_sum_of_subset_of_nonneg (trafficSandwich k x y j r b u).1
    (fun d _ _ => mul_nonneg (slotNN _ _ _ _) (nonnegTable _ _ (slotNN _ _) _ _))



def trafficCost (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (p : Profile) (r : Fin n → ℕ) :=
  if h : r ∈ freeEnds k x y j p then
    netCharge k x y j r (mem_filter.mp h).2.choose *
      table (trafficEdges (traffic k x y r) j) (oneSlotCost j (freeRuns h).choose) 0 false
  else 0

theorem trafficStep {y : Bucket n} {r : Fin n → ℕ} {p : Profile}
    (h : r ∈ endSet k x y j p) :
    costAt k x y j p r * jointCharge k x y j p r ≤ trafficCost k x y j p r ∧
      trafficCost k x y j p r ≤ tightCost k x y j p r := by
  have m := freeCover k x y j p h
  let q := (freeRuns m).choose
  have e : jointPrice k x y j r (chooseRuns h).choose = jointPrice k x y j r q :=
    sum_congr rfl fun d _ => sameCost (chooseRuns h).choose_spec (freeRuns m).choose_spec _
  have pos := (chargedEnd h).1
  rw [jointCharge,dif_pos h,e,trafficCost,tightCost,dif_pos m,dif_pos m]
  rw [costAt,dif_pos h] at pos ⊢
  exact ⟨mul_le_mul_of_nonneg_left (trafficTransfer _ _ _ _ _ _) pos,
    mul_le_mul_of_nonneg_left (tableMono (fun b u => (trafficSandwich k x y j r b u).2) _ (slotNN j q) _ _) pos⟩

variable {B : Type} [Fintype B] [DecidableEq B]

theorem trafficHistogram (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  refine le_trans (jointCensus k hn hj p).1 ?_
  unfold jointBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (supportByLabel k x y j p)
    (fun _ _ _ => nn x _))
  exact sum_le_sum fun r h => (trafficStep h).1.trans (upper x y r h)

theorem trafficMultiset (k : Fin 3) (hn : 0<n) (hj : j<44) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (trafficHistogram k hn hj p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
