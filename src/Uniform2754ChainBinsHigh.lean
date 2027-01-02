import Uniform2754ChainBinsScalar
import Uniform2754ChainHistoryGroupDest
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {d : ℚ} {T : ℕ → ℚ} {G : Table H}

def Radius (u b : ℕ) (s : H → Kind) (d : ℚ) (T z : ℕ → ℚ) (cut : ℕ) :=
  ∀ (A W L : Finset H), A ⊆ Group.pool s .free → W ⊆ Group.pool s .older → L ⊆ Group.pool s .fresh →
    scalarBill u b s A W L d T (decide (population s .center + (A.card+W.card+L.card) ≤ cut)) ≤
      z (A.card+W.card+L.card)

theorem cover (hd : 1 ≤ d) (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    {z : ℕ → ℚ} {cut : ℕ} (hr : Radius u b s d T z cut) (i : ℕ) :
    Cover u b s G i (Uniform2754.Small.waived z (Uniform2754.Small.fee d s)) := by
  intro a ha q hq l hl
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq ha
  obtain ⟨W,sw,cw⟩ := exists_subset_card_eq hq
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq hl
  refine ⟨s,A,W,L,fun _ => rfl,sa,sw,sl,ca,cw,cl,?_⟩
  intro peak
  subst a q l
  have h := hr A W L sa sw sl
  refine (priceBound hd nt cap u b s i (fun _ => peak) A W L (decide (population s .center + (A.card+W.card+L.card) ≤ cut))).trans ?_
  have nd : 0 ≤ d := le_trans zero_le_one hd
  have pf : 0 ≤ fee d s := by unfold fee;positivity
  have pu : 0 ≤ uplift A.card W.card L.card := by unfold uplift;split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pu) pf

theorem scalarCheck (u b cut : ℕ) (z : ℕ → ℕ → ℚ) (hd : 1 ≤ d)
    {prev : ℕ → ℚ} (hr : 0 ≤ rFee u b)
    (symm : Symm G) (ng : ∀ s i, 0 ≤ G s i)
    (nt : ∀ j ≤ Fintype.card H, 0 ≤ T j)
    (cap : ∀ s i, G s i ≤ Uniform2754.Small.scalarTable d T s i)
    (nz : ∀ k ≤ Fintype.card H, ∀ j, 0 ≤ z k j)
    (price : ∀ k ≤ Fintype.card H, ∀ j ≤ Fintype.card H-k,
      Uniform2754.Small.selected (rFee u b) 4 (Fintype.card H-k) j (z k) ≤ prev k*d^j)
    (radius : ∀ s : H → Kind, valid b s → Radius u b s d T (z (population s .center)) cut) :
    Check u b (Uniform2754.Small.scalarTable d prev) G := by
  apply Uniform2754.Small.scalar_step u b z hd hr symm ng nz price
  intro s hs i _
  exact cover hd nt cap (radius s hs) i

#print axioms scalarCheck
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L : Finset H}

def continues (x : Paired.Choice) := x.shape ≠ .dark ∧ output x = .center

def weighted (k : Kind) (q : Prop) (x : Paired.Choice) : ℚ :=
  if x.shape ≠ .dark ↔ q then base k x else 0

def part (u b : ℕ) (k : Kind) (q y : Prop) :=
  ∑ j : Fin (choices u b k).length, let x := (choices u b k).get j
    if continues x ↔ y then weighted k q x else 0

def census (Q : H → Prop → ℚ) (I : Finset H) (f : ℕ → ℚ) :=
  ∑ B ∈ I.powerset, (∏ j ∈ I, Q j (j ∈ B)) * f B.card

theorem censusEq (u b : ℕ) (s : H → Kind) (P : Finset H) (f : ℕ → ℚ) :
    (∑ k ∈ exactKeys u b s P, (∏ j, base (s j) (Group.route k j)) * f (follows (Group.route k))) =
      census (fun j => part u b (s j) (j ∈ P)) univ f := by
  unfold census part
  simp_rw [Fintype.prod_sum]
  simp only [sum_mul]
  rw [sum_comm]
  unfold exactKeys
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  let r := Group.route k
  let Y := univ.filter fun j => continues (r j)
  rw [sum_eq_single Y]
  · have eq (j) : continues (r j) ↔ j ∈ Y := by simp [Y]
    have eprod : (∏ j, @ite ℚ (continues ((choices u b (s j)).get (k j)) ↔ j ∈ Y)
          (@instDecidableIff _ _ (Classical.propDecidable _) (Classical.propDecidable _))
          (weighted (s j) (j ∈ P) ((choices u b (s j)).get (k j))) 0) =
        ∏ j, weighted (s j) (j ∈ P) (r j) := prod_congr rfl (fun j _ => if_pos (eq j))
    rw [eprod]
    have fy : follows (Group.route k) = Y.card := by
      apply congrArg Finset.card
      ext j
      rw [mem_filter,mem_filter];rfl
    rw [fy]
    split
    · rename_i h
      have e (j) : weighted (s j) (j ∈ P) (r j) = base (s j) (r j) := if_pos (h j)
      simp_rw [e]
      rfl
    rename_i h
    rw [not_forall] at h
    obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (show weighted (s j) (j ∈ P) (r j) = 0 from if_neg hj),zero_mul]
  · intro B _ n
    have h : ¬ ∀ j, continues (r j) ↔ j ∈ B := by
      intro h
      exact n (by ext j; simp [Y,h j])
    rw [not_forall] at h
    obtain ⟨j,hj⟩ := h
    refine mul_eq_zero_of_left (prod_eq_zero (mem_univ j) ?_) _
    exact if_neg hj
  simp

theorem high (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older) (l : L ⊆ Group.pool s .fresh)
    (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    scalarBill u b s A W L d T false =
      census (fun j => part u b (s j) (j ∈ roster s A W L)) univ
       (survivalCost d T (population s .center) (A.card+W.card+L.card)) := by
  unfold scalarBill
  simp only [Bool.false_eq_true,if_false,mul_one]
  rw [←sum_subset (rosterSub a w l) (fun k hk bad => by
    unfold base; rw [forcedZero k hk bad false false (fun _ => 0),zero_mul])]
  exact censusEq .. 
#print axioms high
end

section
theorem listEq (xs : List Paired.Choice) (f : Paired.Choice → ℚ) :
    ∑ j : Fin xs.length, f (xs.get j) = (xs.map f).sum := by
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange xs.length).map (f ∘ xs.get)).sum = _
  rw [←List.map_map,List.map_get_finRange]

def contribution (c : Kind) (y : Prop) (x : Paired.Choice) :=
  if continues x ↔ y then weighted c True x else 0

theorem unitPrice (c : Kind) (v : ℚ) (rate : ∀ j, normalizedRate false false 0 c j = v)
    (rs : List Run) (on : ∀ r ∈ rs, r ≠ .dark) (y : Bool) :
    ((rs.map Paired.Choice.plain).map (contribution c (y=true))).sum =
    v * (copies rs y:ℚ) / 16 := by
  induction rs with
  | nil => simp [copies]
  | cons x xs ih =>
    have n := on x (by simp)
    have out (r : Paired.Choice) : output r = .center ↔ (r.shape.atSlot 3).live = true := by
      unfold output
      split_ifs <;> simp_all
    have e : continues (.plain x) ↔ (x.atSlot 3).live = true :=
      (and_iff_right (show (Paired.Choice.plain x).shape ≠ .dark from n)).trans (out _)
    have z : contribution c (y=true) (.plain x) =
        v * (if (x.atSlot 3).live = y then (x.atom 1).copies else 0:ℕ) / 16 := by
      simp only [contribution,e,weighted,Paired.Choice.shape,n,ne_eq,not_false_eq_true,
        iff_self,if_true,base,localCost,if_false,rate]
      cases y <;> cases h : (x.atSlot 3).live <;> simp
    rw [List.map_cons,List.map_cons,List.sum_cons,z,ih (fun r h => on r (by simp [h]))]
    unfold copies
    rw [List.map_cons,List.sum_cons,Nat.cast_add]
    ring

theorem follower (u b : ℕ) (y : Bool) :
    part u b .center True (y=true) = if y then 1/16 else 15/16 := by
  change (∑ j, contribution .center (y=true) ((choices u b .center).get j)) = _
  rw [listEq]
  rw [choices,if_pos rfl,unitPrice _ 1 (fun _ => rfl) rootRuns (by
    intro r h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp) y,initialCopies]
  cases y <;> norm_num

def yes (u b : ℕ) := (16-(2:ℚ)^(starts u b))/32768
def no (u b : ℕ) := 24*(4-(starts u b:ℚ))/32768 - yes u b

theorem arrival (u b : ℕ) {c : Kind} (e : c = .free ∨ c = .fresh ∨ c = .older)
    (y : Bool) : part u b c True (y=true) = if y then yes u b else no u b := by
  have n : c ≠ .center := by rcases e with rfl|rfl|rfl <;> decide
  have r : ∀ j, normalizedRate false false 0 c j = 1/4096 := by
    intro j; rcases e with rfl|rfl|rfl <;> simp [normalizedRate]
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  change (∑ j, contribution c (y=true) ((choices u b c).get j)) = _
  rw [listEq]
  rw [choices,if_neg n,List.map_cons,List.map_cons,List.sum_cons,
    show contribution c (y=true) (.plain .dark) = 0 by simp [contribution,weighted,Paired.Choice.shape],
    zero_add,unitPrice _ _ r _ (by
      intro x hx
      rcases List.mem_append.mp hx with a|a <;> exact (Frame.activeTraits a).1) y]
  rw [show ∀ x : ℚ, 1/4096*x/16=x/(16*4096) from fun _ => by ring]
  cases y
  · exact (survival _ h).2
  exact (survival _ h).1

theorem quietPart (u b : ℕ) {c : Kind} (h : c ≠ .center) (y : Bool) :
    part u b c False (y=true) = if y then 0 else 1 := by
  obtain ⟨j,hj,e⟩ := uniqueQuiet u b h
  change ((choices u b c).get j).shape = .dark at hj
  unfold part
  rw [sum_eq_single j]
  · cases y <;> simp only [continues,weighted,base,localCost,hj] <;> simp
  · intro x _ n
    have ne := mt (e x) n
    change ((choices u b c).get x).shape ≠ .dark at ne
    dsimp only
    split
    · exact if_neg (fun h => h.mp ne)
    rfl
  simp

#print axioms arrival
#print axioms follower
#print axioms quietPart
end

section
variable {H : Type} [DecidableEq H]

theorem addCell (Q : H → Prop → ℚ) {I : Finset H} {j : H} (h : j ∉ I) (f : ℕ → ℚ) :
    census Q (insert j I) f =
      Q j False * census Q I f + Q j True * census Q I (fun x => f (x+1)) := by
  unfold census
  rw [sum_powerset_insert h,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro B hb
    have n : j ∉ B := fun hj => h (mem_powerset.mp hb hj)
    rw [prod_insert h]
    simp [n,mul_assoc]
  apply sum_congr rfl
  intro B hb
  have n : j ∉ B := fun hj => h (mem_powerset.mp hb hj)
  rw [prod_insert h,card_insert_of_notMem n,mul_assoc]
  have e : (∏ a ∈ I, Q a (a ∈ insert j B)) = ∏ a ∈ I, Q a (a ∈ B) := by
    apply prod_congr rfl
    intro a ha
    have : a ≠ j := fun t => h (t ▸ ha)
    simp [this]
  rw [e];simp

def conv (a b : ℚ) : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0,f => f
  | n+1,f => fun j => a*conv a b n f j + b*conv a b n f (j+1)

theorem slide (a b : ℚ) (n : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    conv a b n (fun x => f (x+1)) j = conv a b n f (j+1) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [conv,ih]

def mix (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) (i : ℕ) :=
  conv a b k (conv c d m f) i

theorem addSecond (a b c d : ℚ) (k m : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    mix a b c d k (m+1) f i =
     c * mix a b c d k m f i + d * mix a b c d k m f (i+1) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold mix at *
    rw [conv]; dsimp only; rw [ih,ih,conv]; dsimp only
    ring

theorem counts (Q : H → Prop → ℚ) (C A : Finset H) (dis : Disjoint C A)
    (a b c d : ℚ)
    (first : ∀ j ∈ C, Q j False = a ∧ Q j True = b)
    (other : ∀ j ∈ A, Q j False = c ∧ Q j True = d)
    (quiet : ∀ j, j ∉ C → j ∉ A → Q j False = 1 ∧ Q j True = 0)
    (I : Finset H) (f : ℕ → ℚ) :
    census Q I f = mix a b c d (I ∩ C).card (I ∩ A).card f 0 := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [census,mix,conv]
  | @insert j I hj ih =>
    rw [addCell Q hj,ih,ih]
    have sh (k m : ℕ) : mix a b c d k m (fun x => f (x+1)) 0 = mix a b c d k m f 1 := by
      unfold mix
      rw [show conv c d m (fun x => f (x+1)) = fun x => conv c d m f (x+1) from
        funext (slide c d m f)]
      exact slide .. 
    rw [sh]
    have pos (S : Finset H) (h : j ∈ S) : (insert j I ∩ S).card = (I ∩ S).card+1 := by
      rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [hj])]
    have neg (S : Finset H) (h : j ∉ S) : (insert j I ∩ S).card = (I ∩ S).card := by
      rw [insert_inter_of_notMem h]
    by_cases z : j ∈ C
    · have y := disjoint_left.mp dis z
      rw [(first j z).1,(first j z).2,pos C z,neg A y]
      rfl
    rw [neg C z]
    by_cases y : j ∈ A
    · rw [(other j y).1,(other j y).2,pos A y,addSecond]
    rw [(quiet j z y).1,(quiet j z y).2,neg A y,one_mul,zero_mul,add_zero]

#print axioms counts
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L : Finset H}

def overflow (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) (k m : ℕ) :=
  mix (15/16) (1/16) (no u b) (yes u b) k m (survivalCost d T k m) 0

theorem highEq (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older)
    (l : L ⊆ Group.pool s .fresh) (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    scalarBill u b s A W L d T false =
      overflow u b d T (population s .center) (A.card+W.card+L.card) := by
  let C := Group.pool s .center
  let B := A ∪ W ∪ L
  let P := roster s A W L
  have cp : P = C ∪ B := by simp [P,C,B,roster,union_assoc]
  have inside (j : H) (h : j ∈ B) : s j = .free ∨ s j = .fresh ∨ s j = .older := by
    rcases mem_union.mp h with q|q
    · rcases mem_union.mp q with e|e
      · exact .inl (mem_filter.mp (a e)).2
      exact .inr (.inr (mem_filter.mp (w e)).2)
    exact .inr (.inl (mem_filter.mp (l q)).2)
  have dis : Disjoint C B := by
    apply disjoint_left.mpr
    intro j hj y
    have h := inside j y
    rw [(mem_filter.mp hj).2] at h
    simp at h
  have c : C.card = population s .center := rfl
  have m : B.card = A.card+W.card+L.card := by
    have h := rosterCard a w l
    rw [←show P = roster s A W L by rfl,cp,card_union_of_disjoint dis,c] at h
    omega
  let Q := fun j => part u b (s j) (j ∈ P)
  have f (j) (h : j ∈ C) : Q j False = 15/16 ∧ Q j True = 1/16 := by
    have z : j ∈ P := cp ▸ mem_union_left _ h
    simp only [Q,(mem_filter.mp h).2,z]
    exact ⟨by simpa using follower u b false,by simpa using follower u b true⟩
  have g (j) (h : j ∈ B) : Q j False = no u b ∧ Q j True = yes u b := by
    have z : j ∈ P := cp ▸ mem_union_right _ h
    simp only [Q,z]
    exact ⟨by simpa using arrival u b (inside j h) false,by simpa using arrival u b (inside j h) true⟩
  have q (j) (hc : j ∉ C) (ha : j ∉ B) : Q j False = 1 ∧ Q j True = 0 := by
    have n : s j ≠ .center := fun e => hc (mem_filter.mpr ⟨mem_univ _,e⟩)
    have z : j ∉ P := by simp [cp,hc,ha]
    simp only [Q,z]
    exact ⟨by simpa using quietPart u b n false,by simpa using quietPart u b n true⟩
  rw [high a w l]
  refine (counts Q C B dis _ _ _ _ f g q univ _).trans ?_
  rw [univ_inter,univ_inter,c,m]
  rfl

theorem radius {d : ℚ} {T z : ℕ → ℚ} {cut : ℕ}
    (large : ∀ m ≤ (Group.pool s .free).card + (Group.pool s .older).card + (Group.pool s .fresh).card,
      cut < population s .center + m → overflow u b d T (population s .center) m ≤ z m)
    (small : ∀ (A W L : Finset H), A ⊆ Group.pool s .free → W ⊆ Group.pool s .older → L ⊆ Group.pool s .fresh →
      population s .center + (A.card+W.card+L.card) ≤ cut →
      scalarBill u b s A W L d T true ≤ z (A.card+W.card+L.card)) :
    Radius u b s d T z cut := by
  intro A W L a w l
  by_cases h : population s .center + (A.card+W.card+L.card) ≤ cut
  · rw [decide_eq_true h]
    exact small A W L a w l h
  rw [decide_eq_false h,highEq a w l]
  exact large _ (Nat.add_le_add (Nat.add_le_add (card_le_card a) (card_le_card w)) (card_le_card l))
    (Nat.lt_of_not_ge h)

#print axioms radius
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
