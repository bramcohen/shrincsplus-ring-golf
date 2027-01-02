import Uniform2754HighSourceOrbitInnerPoint
import Alias29ContactsPairSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
open Finset Contacts Cover PhysicalRanks Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
section
variable {a w : Path} {s i : ℕ} {d : Fin 4}

theorem zeroAlias (m : markAt a w i 0 1) :
    AliasSite (a.site (i+1)) (w.site (i+1)) := by
  have h : (frame w i).atSite 0 (a.site (i+1)) (1024+1) := m.2.2
  have r := origin w i
  unfold AliasSite
  cases e : (frame w i).reverse <;>
    simp only [FrameOf.atSite,orient,e,Geometry.same,Bool.false_eq_true,↓reduceIte,
      Geometry.size,pow_zero,one_mul] at h r ⊢ <;> omega

theorem zeroDark (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    Models a w s .dark := by
  have arrival (u : ℕ) (lo : s ≤ u) (hi : u<s+4) : (event a w u).arrival ≠ true := by
    by_cases k : u ≤ s+d.val
    · rw [priorSilent m (by decide) k (by omega)]
      decide
    obtain ⟨j,rfl⟩ : ∃ j,u=s+d.val+1+j := ⟨u-(s+d.val+1),by omega⟩
    by_cases b : j=0
    · subst j; exact quiet
    intro e
    rw [arrivalEq] at e
    rcases returnUsed m (by decide) e with p|p <;> omega
  refine ⟨trivial,?_⟩
  intro u hu
  change event a w (s+u) = .silent
  induction u with
  | zero => exact priorSilent m (by decide) (by omega) (by omega)
  | succ u ih =>
    have c : (event a w (s+u.succ)).central ≠ true := by
      rw [Nat.add_succ,←eventCarry,ih (by omega)]
      decide
    have b := arrival (s+u.succ) (by omega) (by omega)
    cases h : event a w (s+u.succ) <;> simp [h,Event.central,Event.arrival] at c b ⊢

theorem zeroNotExposed (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    ¬exposed a w s d := by
  rintro (e|⟨c,h,j,l,x,g,v⟩)
  · exact e (zeroDark m quiet)
  have r := zeroAlias m
  rw [show s+d.val+1=s+c.val+1+(d.val-c.val) by omega] at r
  rcases returnAlias v l r with t|t
  · exact (ne_of_lt g) t.2
  omega
#print axioms zeroNotExposed
end

section
section
variable {I : Type} {a : I → Path} {w : Path} {s : ℕ} {d : Fin 4}

def inside (a : I → Path) (w : Path) (s : ℕ) (d : Fin 4) :=
  Wave.InnerQuota.credit (frame w (s+d.val)) (paths a) (s+d.val+1)

theorem firstFree {i : I} (m : markAt (a i) w (s+d.val) 0 0) :
    inside a w s d i = 0 := by
  have r : (frame w (s+d.val)).marker (paths a) (s+d.val+1) 0 0 i := m
  rw [inside,Wave.InnerQuota.credit,Wave.InnerQuota.measured r (by decide)]
  rfl

theorem reused {i : I} (small : d.val ≤ 2) (old : exposed (a i) w s d)
    (quiet : (event (a i) w (s+d.val+1)).arrival ≠ true) :
    inside a w s d i ≤ (if d.val=2 then 4 else 0) := by
  by_cases e : 0 < inside a w s d i
  · unfold inside at *
    obtain ⟨j,h,x,m,u,v⟩ := Wave.InnerQuota.point e
    change markAt (a i) w (s+d.val) j x at m
    rcases v with v|⟨rfl,rfl⟩
    · have := clash old m v (by omega)
      have ej : j=7 := by omega
      subst j
      have b := Wave.InnerQuota.bound (i:=7) (x:=x) (by decide)
      rw [u,if_pos (show d.val=2 by omega)]
      omega
    exact (zeroNotExposed m quiet old).elim
  omega
#print axioms firstFree
#print axioms reused
end

section
variable {a w : Path} {s i h k : ℕ} {y : ℤ} {d : Fin 4}

def reserved (a w : Path) (s : ℕ) (d : Fin 4) :=
  exposed a w s d ∨ ∃ c : Fin 4,c.val<d.val ∧ markAt a w (s+c.val) 0 1

theorem nextReserved (m : markAt a w i 0 1)
    (v : markAt a w (i+1+h) k y) (b : y < Geometry.size k) :
    10 ≤ h+1+k := by
  obtain ⟨z,g,e,r⟩ := nestedCone v b
  have c := coexist (a:=a) (i:=i+1) m.2.2 r
  rcases laterMarker (by decide : 0 ≤ 8) m.1 m.2.1 g e c with u|u
  · omega
  have q := u.2
  omega

theorem reservedClash (old : reserved a w s d)
    (v : markAt a w (s+d.val) k y) (b : y < Geometry.size k) (l : k≤8) :
    9 ≤ d.val+k := by
  rcases old with e|⟨c,h,m⟩
  · exact clash e v b l
  rw [show s+d.val=s+c.val+1+(d.val-c.val-1) by omega] at v
  have := nextReserved m v b
  omega

theorem reservedSilent (m : markAt a w (s+d.val) 0 1)
    (quiet : (event a w (s+d.val+1)).arrival ≠ true) :
    ¬reserved a w s d := by
  rintro (h|⟨c,lt,p⟩)
  · exact zeroNotExposed m quiet h
  have r := zeroAlias m
  rw [show s+d.val+1=s+c.val+1+(d.val-c.val) by omega] at r
  rcases returnAlias p (by decide) r with t|t <;> omega
variable {I : Type} {p : I → Path}
theorem reservedCost {i : I} (small : d.val ≤ 2) (old : reserved (p i) w s d)
    (quiet : (event (p i) w (s+d.val+1)).arrival ≠ true) :
    inside p w s d i ≤ (if d.val=2 then 4 else 0) := by
  by_cases e : 0 < inside p w s d i
  · unfold inside at *
    obtain ⟨j,h,x,m,u,v⟩ := Wave.InnerQuota.point e
    change markAt (p i) w (s+d.val) j x at m
    rcases v with v|⟨rfl,rfl⟩
    · have := reservedClash old m v (by omega)
      have ej : j=7 := by omega
      subst j
      have b := Wave.InnerQuota.bound (i:=7) (x:=x) (by decide)
      rw [u,if_pos (show d.val=2 by omega)]
      omega
    exact (reservedSilent m quiet old).elim
  omega
#print axioms reservedCost
#print axioms reservedClash
#print axioms reservedSilent
end

variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
    {R : Ranks I} {s q z : ℕ} {d : Fin 4}

def quarterGoal (q z s : ℕ) (d : Fin 4) (n : ℕ) :=
  256-Wave.residual q z (s+d.val+1) 10 256-4*q-n*(if d.val=2 then 4 else 0)

theorem quarter (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (small : d.val ≤ 2)
    (quiet : ∀ i,(event (a i) w (s+d.val+1)).arrival ≠ true)
    (A : Finset I) (paid : ∀ i ∈ A,reserved (a i) w s d)
    {owner : I} (first : markAt (a owner) w (s+d.val) 0 0) :
    ∃ V,Disjoint A V ∧ owner∉V ∧
      trimmed V (inside a w s d) (quarterGoal q z s d A.card) ∧
      ∀ i∈V,0 < inside a w s d i := by
  let F := inside a w s d
  let g := fun i => if i ∈ A then 0 else F i
  rw [show 45-(s+d.val)=46-(s+d.val+1) by omega] at e
  have unvisited : ¬Visited (paths a) (s+d.val+1) (Sibling w (s+d.val)) := fun h => free (Or.inl h)
  have low := Wave.InnerQuota.demand (f:=frame w (s+d.val)) e unvisited (by omega) hq v
  have l : quarterGoal q z s d A.card ≤ ∑ i,g i := by
    have u : ∑ i ∈ A,F i ≤ A.card*(if d.val=2 then 4 else 0) := by
      simpa using (sum_le_sum (s:=A) fun i hi => reservedCost (p:=a) small (paid i hi) (quiet i))
    have p : ∑ i,F i = (∑ i ∈ A,F i) + ∑ i,g i := by
      have eq := sum_filter_add_sum_filter_not univ (fun i => i ∈ A) F
      simpa [sum_filter,g] using eq.symm
    change 256-Wave.residual q z (s+d.val+1) 10 256-4*q ≤ ∑ i,F i at low
    unfold quarterGoal
    omega
  obtain ⟨V,sel⟩ := Wave.select l
  have pos (i : I) (h : i∈V) : 0 < g i := by
    have t := sel.trim i h
    have b := sel.paid
    omega
  have away (i : I) (h : i∈V) : i∉A := fun m => (ne_of_gt (pos i h)) (if_pos m)
  have eq (i : I) (h : i∈V) : g i=inside a w s d i := if_neg (away i h)
  have yes (i : I) (h : i∈V) : 0 < inside a w s d i := (eq i h) ▸ pos i h
  refine ⟨V,disjoint_left.mpr (fun _ ha hv => away _ hv ha),?_,?_,yes⟩
  · intro h
    exact (ne_of_gt (yes owner h)) (firstFree first)
  have m := sum_congr (Eq.refl V) eq
  unfold trimmed
  rw [←m]
  exact ⟨sel.paid,fun i hi => by rw [←eq i hi];exact sel.trim i hi⟩
#print axioms quarter
end

section
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
    {R : Ranks H} {s q z J : ℕ} {d : Fin 4}

theorem outerBound (h : J ≤ 8) (i : H) (e : reserved (a i) w s d) :
    scoreAt a w s d J i ≤ 2^(d.val+1)-2^(9-J) := by
  by_cases pos : 0 < scoreAt a w s d J i
  · unfold scoreAt at pos ⊢
    obtain ⟨j,b,x,m,l,u,t⟩ := Wave.chosen pos
    have p := size_pos j
    have c := reservedClash e (k:=j) (y:=x) m (by omega) (by omega)
    rw [u]
    exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ l).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _
  omega
theorem trimReserved (h : J ≤ 8) {A : Finset H} {n : ℕ}
    (old : ∀ i ∈ A,reserved (a i) w s d)
    (low : n ≤ ∑ i,scoreAt a w s d J i) :
    ∃ V,Disjoint A V ∧ Wave.Selection (fun i => if i ∈ A then 0 else scoreAt a w s d J i)
      (n-A.card*(2^(d.val+1)-2^(9-J))) V := by
  let f := scoreAt a w s d J
  let g := fun i => if i ∈ A then 0 else f i
  let k := n-A.card*(2^(d.val+1)-2^(9-J))
  have l : k ≤ ∑ i,g i := by
    have u : ∑ i ∈ A,f i ≤ A.card*(2^(d.val+1)-2^(9-J)) := by
      simpa using (sum_le_sum (s:=A) fun i hi => outerBound h i (old i hi))
    have p : ∑ i,f i = (∑ i ∈ A,f i) + ∑ i,g i := by
      have eq := sum_filter_add_sum_filter_not univ (fun i => i ∈ A) f
      simpa [sum_filter,g] using eq.symm
    change n ≤ ∑ i,f i at low
    unfold k;omega
  obtain ⟨V,hv⟩ := Wave.select l
  refine ⟨V,disjoint_left.mpr ?_,hv⟩
  intro i hi hv1
  have z := hv.trim i hv1
  have gg : g i=0 := if_pos hi
  rw [gg,add_zero] at z
  exact (not_lt.mpr hv.paid) z
theorem reservePart (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)))
    (free : ¬covered w a R (s+d.val))
    (A : Finset H) (paid : ∀ i ∈ A,reserved (a i) w s d) :
    ∃ V t,Disjoint A V ∧ Part s q z d A.card V t ∧
      ∀ i ∈ V,(t i).keeps s (a i) w := by
  let J := depth s d A.card
  have h : J ≤ 8 := by unfold J depth;split <;> omega
  obtain ⟨V,dis,pay⟩ := trimReserved h paid (need hs hq v e free J)
  let g := fun i => if i ∈ A then 0 else scoreAt a w s d J i
  have eq (i) (hi : i ∈ V) : g i = scoreAt a w s d J i :=
    if_neg (fun ha => disjoint_left.mp dis ha hi)
  have pos (i) (hi : i ∈ V) : 0 < scoreAt a w s d J i := by
    have l : invoice q z s d A.card ≤ ∑ j ∈ V,g j := pay.paid
    have u : (∑ j ∈ V,g j) < invoice q z s d A.card+g i := pay.trim i hi
    rw [eq i hi] at u;omega
  choose! t ht using fun i hi => selectOne h (pos i hi)
  have sm : ∑ j ∈ V,(t j).credit J = ∑ j ∈ V,g j :=
    sum_congr rfl fun j hj => (ht j hj).2.2.2.1.trans (eq j hj).symm
  refine ⟨V,t,dis,⟨le_trans pay.paid sm.ge,?_⟩,fun i hi => (ht i hi).2.2.2.2⟩
  intro i hi
  obtain ⟨a,b,c,l,_⟩ := ht i hi
  refine ⟨a,b,c,?_⟩
  change (∑ j ∈ V,(t j).credit J) < invoice q z s d A.card+(t i).credit J
  rw [sm,l,←eq i hi]
  exact pay.trim i hi

/-- Selected inner witnesses retain the required exclusion against every later slot. -/
theorem reservedLater {e : Fin 4} {i : H} (u : d.val < e.val)
    (p : 0 < inside a w s d i) : reserved (a i) w s e := by
  unfold inside at p
  obtain ⟨j,h,x,m,_,v⟩ := Wave.InnerQuota.point p
  change markAt (a i) w (s+d.val) j x at m
  rcases v with v|⟨rfl,rfl⟩
  · exact Or.inl (Or.inr ⟨d,u,j,by omega,x,v,m⟩)
  exact Or.inr ⟨d,u,m⟩

theorem monotone {e : Fin 4} {i : H} (u : d.val < e.val)
    (old : reserved (a i) w s d) : reserved (a i) w s e := by
  rcases old with (n|⟨c,m,t⟩)|⟨c,m,t⟩
  · exact Or.inl (Or.inl n)
  · exact Or.inl (Or.inr ⟨c,lt_trans m u,t⟩)
  exact Or.inr ⟨c,lt_trans m u,t⟩
#print axioms reservePart
#print axioms reservedLater
#print axioms monotone
end

section
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → Path} {w : Path}
  {R : Ranks I} {s q z : ℕ} {d : Fin 4}

def Funds (a : I → Path) (w : Path) (s q z : ℕ) (d : Fin 4) (A V : Finset I)
    (t : I → Ticket) (next : Finset I → ℚ) (price : ℚ) :=
  (∃ widths, Policy (fun i => (t i).credit (depth s d A.card)) price
    widths V (goal q z s d A.card) q (fun S => next (A ∪ S))) ∨
  (d.val ≤ 2 ∧ (∀ i,(event (a i) w (s+d.val+1)).arrival ≠ true) ∧
    ∃ i∈V,markAt (a i) w (s+d.val) 0 0 ∧
      ∀ U,Disjoint A U → i∉U →
      trimmed U (inside a w s d) (quarterGoal q z s d A.card) →
      (∀ j∈U,0 < inside a w s d j) →
      ∃ widths,Policy (inside a w s d) price widths U (quarterGoal q z s d A.card) q
        (fun S => next (insert i (A ∪ S))))

theorem finish {V : Finset I} {next : Finset I → ℚ} {price : ℚ}
    (p : Pays V next price) (future : ∀ S ⊆ V,1 ≤ next S) : 1 ≤ price := by
  obtain ⟨m,nn,full,bill⟩ := p
  refine full.trans (le_trans (sum_le_sum ?_) bill)
  intro S h
  have sub := mem_powerset.mp h
  exact le_mul_of_one_le_right (nn S sub) (future S sub)

theorem dual (hs : s+4 ≤ 36) (hq : Fintype.card I ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (cost : List (Fin 4) → Finset I → ℚ)
    (endCost : ∀ A,1 ≤ cost [] A)
    (skip : ∀ d ds A,covered w a R (s+d.val) → cost ds A ≤ cost (d::ds) A)
    (charge : ∀ d ds A,busy a w s ⊆ A → (∀ j∈A,reserved (a j) w s d) →
      deficit a w R s d → ∀ V t,Disjoint A V → Part s q z d A.card V t →
      (∀ j ∈ V,(t j).keeps s (a j) w) → Funds a w s q z d A V t (cost ds) (cost (d::ds) A))
    (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val)) (A : Finset I)
    (inc : busy a w s ⊆ A) (old : ∀ d∈ds,∀ j∈A,reserved (a j) w s d) :
    1 ≤ cost ds A := by
  induction ds generalizing A with
  | nil => exact endCost A
  | cons d ds ih =>
    obtain ⟨prior,rest⟩ := List.pairwise_cons.mp sort
    have prev (b : Fin 4) (h : b∈ds) := old b (List.mem_cons_of_mem _ h)
    by_cases h : covered w a R (s+d.val)
    · exact (ih rest A inc prev).trans (skip d ds A h)
    have ex := old d List.mem_cons_self
    obtain ⟨V,t,dis,part,keep⟩ := reservePart hs hq v ((e d).resolve_right h) h A ex
    have carry (b : Fin 4) (m : b∈ds) (j : I) (hj : j∈V) : reserved (a j) w s b := by
      apply Or.inl
      apply earlier (t:=t j) _ (keep j hj)
      rw [(part.2 j hj).1]
      exact prior _ m
    rcases charge d ds A inc ex h V t dis part keep with ⟨_,plan⟩|⟨small,quiet,i,hi,m,offer⟩
    · refine finish (replay plan (fromPart part) ((card_le_univ V).trans hq)) ?_
      intro S sub
      refine ih rest _ (inc.trans subset_union_left) ?_
      intro b hb j hj
      exact (mem_union.mp hj).elim (prev b hb j) (fun g => carry b hb j (sub g))
    obtain ⟨U,sep,ne,trim,pos⟩ := quarter hs hq v ((e d).resolve_right h) h small quiet A ex m
    obtain ⟨_,plan⟩ := offer U sep ne trim pos
    refine finish (replay plan trim ((card_le_univ U).trans hq)) ?_
    intro S sub
    refine ih rest _ (inc.trans (subset_union_left.trans (subset_insert _ _))) ?_
    intro b hb j hj
    rcases mem_insert.mp hj with rfl|g
    · exact carry b hb _ hi
    rcases mem_union.mp g with was|added
    · exact prev _ hb j was
    exact reservedLater (prior _ hb) (pos j (sub added))
#print axioms dual
end

variable {a w : Path} {i : ℕ}

theorem exactSite (m : markAt a w i 0 1) :
    a.site (i+1)=pairSite (w.site (i+1)) (w.dir i) false := by
  have h : (frame w i).atSite 0 (a.site (i+1)) (1024+1) := m.2.2
  have r := origin w i
  have e : (frame w i).reverse = !(w.dir i) := rfl
  apply Fin.ext
  have l := (a.site (i+1)).isLt
  have g := (w.site (i+1)).isLt
  cases p : w.dir i <;>
    simp only [FrameOf.atSite,orient,e,p,Geometry.same,Bool.false_eq_true,↓reduceIte,
      Geometry.size,pow_zero,one_mul,pairSite,Bool.not_true,Bool.not_false] at h r ⊢ <;> omega

theorem forcedBit (m : markAt a w i 0 1)
    (quiet : (event a w (i+1)).arrival ≠ true) :
    w.dir i ≠ w.dir (i+1) ∧ a.dir (i+1)=w.dir (i+1) := by
  rw [event,exactSite m,innerChoice] at quiet
  cases b : w.dir i <;> cases c : w.dir (i+1) <;> cases d : a.dir (i+1) <;>
    simp [b,c,d,innerEvent,Event.arrival] at quiet ⊢

theorem bitFee (y : Site) (d c : Bool) :
    (∑ b : Bool,Masks.ind ((emit (pairSite y d false) b y c).arrival ≠ true))/2 =
      if d=c then 0 else (1:ℚ)/2 := by
  rw [Fintype.sum_bool,innerChoice,innerChoice]
  cases d <;> cases c <;> norm_num [Masks.ind,innerEvent,Event.arrival]
#print axioms forcedBit
#print axioms bitFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.HighSourceQuota
