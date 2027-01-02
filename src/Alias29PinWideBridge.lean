import Alias29PinWideOffer
import Alias29PinWideEnroll
import Alias29PinWideAdmit
import Alias29PinWideRestrict
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
section
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {a : H → Path} {q z : ℕ} {b : Fin 11} {d : Fin 4}
theorem portionNN (a : H → Path) (w : Path) (i : Fin 11) (q z : ℕ) :
    0 ≤ portion a w i q z := nonnegAvg _
theorem laterZero {s : ℕ} (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (hb : 4*(b.val+1) ≤ s) (r : Ranks H) (fail : ¬test a w s q z r) :
    later b d w a r=0 := by
  have e (c : H → Column) (x : Column) : ¬beyond b d w a r c x :=
    fun h => fail (actual hs hq v hb h)
  simp [later,Masks.ind,e,avg]
theorem endPoint (hb : b.val ≤ 8) (r : Ranks H) : later b d w a r ≤ finalMean w a r := by
  apply avgMono
  intro c
  apply avgMono
  intro x
  have h : beyond b d w a r c x → finalEight w a r x c := by
    intro v
    exact ⟨fun i => v.2.2.2.1 _ (by omega) (by omega),v.2.2.2.2⟩
  simp only [Masks.ind]
  split_ifs <;> try norm_num
  all_goals tauto
theorem twelve (hq : Fintype.card H ≤ q) (v : Wave.valid q z) (hb : b.val ≤ 7) :
    avg (later b d w a) ≤ portion a w 8 q z * avg (finalMean w a) := by
  rw [←independent 8 _ (finalStable 8 (by decide))]
  apply avgMono
  intro r
  split
  · exact endPoint (by omega) r
  rename_i h
  exact (laterZero (s:=32) (by decide) hq v (by omega) r h).le
theorem sixteen (hq : Fintype.card H ≤ q) (v : Wave.valid q z) (hb : b.val ≤ 6) :
    avg (later b d w a) ≤ portion a w 7 q z * (portion a w 8 q z * avg (finalMean w a)) := by
  let F := fun r => if test a w 32 q z r then finalMean w a r else 0
  have ok (x : Row H 7) (r : Ranks H) : F (put 7 x r)=F r := by
    have h : deficit a w (put 7 x r) 32 = deficit a w r 32 := by
      funext k
      exact propext (not_congr (unchanged w a 7 x r (32+k.val) (by omega) (by omega)))
    unfold F
    apply if_congr _ (finalStable 7 (by decide) x r) rfl
    unfold test;rw [h]
  have k : avg F = portion a w 8 q z * avg (finalMean w a) :=
    independent 8 _ (finalStable 8 (by decide))
  rw [←k,←independent 7 F ok]
  apply avgMono
  intro r
  unfold F
  split
  · split
    · exact endPoint (by omega) r
    rename_i h
    exact (laterZero (s:=32) (by decide) hq v (by omega) r h).le
  rename_i h
  exact (laterZero (s:=28) (by decide) hq v (by omega) r h).le
#print axioms sixteen
#print axioms twelve
end

section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M N : H → ℚ} {V : H → Finset X}
  {r : H → Run} {m : H → Bool} {T : ℕ → ℕ → ℚ}
def plainAfter (g : H → Status) (b : ℕ) (r : H → Run) (m : H → Bool) :=
  fun j => (g j).after b (.plain (r j)) (m j)
def funds (u q z : ℕ) (T : ℕ → ℕ → ℚ) (v : H → Status) (r : H → Run)
    (P : Row H 8 → ℚ) :=
  ∀ x,∀ A : Finset (H → Option Ticket),
    (∀ o ∈ A, approved 32 q z (deficient r 8 x) r o) →
    ∑ o ∈ A,billable v u o T ≤ P x
theorem funded [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 8 (M j) (g j))
    (sub : ∀ j,V j ⊆ S j) (ne : ∀ j,(V j).Nonempty)
    (model : ∀ j,∀ x ∈ V j,Models (p x) w 32 (r j))
    (next : ∀ j,Paired.History p key w (V j) 9 (N j) (plainAfter g 8 r m j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Row H 8 → ℚ} (price : funds u q z T (plainAfter g 8 r m) r P) :
    (∑ a ∈ Fintype.piFinset V,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,N j)*avg P := by
  simp only [portion,←avgRight,←sumAvg8,←avgTimes]
  apply avgMono
  intro x
  obtain ⟨A,l,e⟩ := auction (p:=p) (w:=w) V model x q z
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (price x A l) (prod_nonneg fun j _ => nz j)))
  rw [mul_sum]
  exact sum_le_sum fun o ho => reservedCost hu hw old sub ne (m:=m) (r:=fun j => .plain (r j))
    (fun j y hy => ⟨model j y hy,trivial⟩) next o (l o ho).2 T cap
#print axioms funded
end

section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u b : ℕ} {key : X → Fin u} {M : H → ℚ}
def fee (u b : ℕ) (v : Status) (r : Run) := Paired.cost v u b true (.plain r)
def available (u b : ℕ) (v : H → Status) :=
  Fintype.piFinset fun j => (Paired.menu (v j) u b).toFinset
def totalFee (u b : ℕ) (v : H → Status) (F : (H → Run) → ℚ) :=
  ∑ r ∈ available u b v,(∏ j,fee u b (v j) (r j))*F r
theorem allRuns [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (hb : b<11)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) b (M j) (g j))
    (f : (H → Path) → ℚ) (F : (H → Run) → ℚ) (nf : ∀ a,0 ≤ f a)
    (nF : ∀ r ∈ available u b g,0 ≤ F r)
    (step : ∀ r ∈ available u b g,∀ (V : H → Finset X) (N : H → ℚ),
      (∀ j,V j ⊆ S j) → (∀ j,(V j).Nonempty) →
      (∀ j,∀ x ∈ V j,Models (p x) w (4*b) (r j)) →
      (∀ j,Paired.History p key w (V j) (b+1) (N j) ((g j).after b (.plain (r j)) true)) →
      (∑ a ∈ Fintype.piFinset V,f (p ∘ a)) ≤ (∏ j,N j)*F r) :
    (∑ a ∈ Fintype.piFinset S,f (p ∘ a)) ≤ (∏ j,M j)*totalFee u b g F := by
  let family := fun r : H → Run => fun j => Paired.sector p w b (S j) (.plain (r j))
  have m (r : H → Run) (j) (x) (hx : x ∈ family r j) :
      Choice.Matches (p x) w (4*b) (.plain (r j)) := (mem_filter.mp hx).2
  have sub (r : H → Run) (j) : family r j ⊆ S j := filter_subset _ _
  have next (r : H → Run) (j) (l : (family r j).Nonempty) :=
    Paired.advance hu hw (hp j) hb (old j) (sub r j) l (m r j) true (allPaid _)
  let A := available u b g
  have take (a : H → X) (h : a ∈ Fintype.piFinset S) :
      ∃ i : ↥A,a ∈ Fintype.piFinset (family i.val) := by
    choose r hr using fun j => classify (p (a j)) w (4*b)
    have z : ∀ j,a j ∈ family r j := fun j =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp h j,hr j,trivial⟩
    exact ⟨⟨r,Fintype.mem_piFinset.mpr fun j => List.mem_toFinset.mpr (next r j ⟨_,z j⟩).1⟩,
      Fintype.mem_piFinset.mpr z⟩
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  refine (splitSum _ (fun i : ↥A => Fintype.piFinset (family i.val)) take
    (fun a => f (p ∘ a)) (fun _ => nf _)).trans ?_
  rw [totalFee,mul_sum]
  conv_rhs => rw [←sum_attach]
  apply sum_le_sum
  intro i _
  let r := i.val
  rw [←mul_assoc,←prod_mul_distrib]
  by_cases ne : ∀ j,(family r j).Nonempty
  · exact step r i.property _ _ (sub r) ne (fun j x hx => (m r j x hx).1)
      (fun j => (next r j (ne j)).2)
  have e : Fintype.piFinset (family r)=∅ := eq_empty_of_forall_notMem
    (fun a ha => ne (fun j => ⟨_,Fintype.mem_piFinset.mp ha j⟩))
  change (∑ a ∈ Fintype.piFinset (family r),_) ≤ _
  rw [e,sum_empty]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg (nz j) (Paired.costPos ..)) (nF _ i.property)
#print axioms allRuns
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}
def budget (g : H → Status) (u q z : ℕ) (T : ℕ → ℕ → ℚ)
    (P : (H → Run) → Row H 8 → ℚ) :=
  ∀ r ∈ available u 8 g,funds u q z T (plainAfter g 8 r (fun _ => true)) r (P r)
theorem block [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : (H → Run) → Row H 8 → ℚ} (price : budget g u q z T P) :
    (∑ a ∈ Fintype.piFinset S,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (P r)) := by
  refine allRuns hu hw (by decide : 8<11) hp old
    (fun a => portion a w 8 q z * finalValue w a) _ (fun a =>
      mul_nonneg (portionNN ..) (finalNN ..)) ?_ ?_
  · intro r hr
    have h (x) : 0 ≤ P r x := by
      simpa using price r hr x ∅ (by simp)
    exact div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
  intro r hr V N sub ne model next
  exact funded hu hw old sub ne model (m:=fun _ => true) next cap (price r hr)
theorem lastTwelve [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : (H → Run) → Row H 8 → ℚ} (price : budget g u q z T P)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    {b : Fin 11} (hb : b.val ≤ 7) (d : Fin 4) :
    (∑ a ∈ Fintype.piFinset S,avg (later b d w (p ∘ a))) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (P r)) := by
  refine le_trans ?_ (block hu hw hp old cap price)
  exact sum_le_sum fun _ _ => twelve hq v hb
#print axioms lastTwelve
end

section
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u : ℕ} {key : X → Fin u} {U V Z L : Finset X} {v : Status} {M N A : ℚ}
def pairStatus (v : Status) (f o : Option Ticket) :=
  match f with
  | none => nameAfter v o
  | some _ => Status.pending
def pairWeight (v : Status) (u : ℕ) (f o : Option Ticket) :=
  match f,o with
  | none,_ => ticketQuote v u o
  | some t,none => t.fee 28 (t.rate u 7 v)
  | some t,some b => b.fee 32 (reused (28+t.d.val) t.j (t.rate u 7 v))
theorem double (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w U 7 M v) (sv : V ⊆ U) (nv : V.Nonempty)
    (sz : Z ⊆ V) (nz : Z.Nonempty) (s : L ⊆ Z) {r b : Run}
    (mv : ∀ x ∈ V, Models (p x) w 28 r)
    (mz : ∀ x ∈ Z, Models (p x) w 32 b)
    (mid : Paired.History p key w V 8 A (v.after 7 (.plain r) true))
    (next : Paired.History p key w Z 9 N ((v.after 7 (.plain r) true).after 8 (.plain b) true))
    (f o : Option Ticket)
    (df : ∀ t,f=some t → r=.dark ∧ b=.dark)
    (dg : ∀ t,o=some t → b=.dark)
    (hf : ∀ t,f=some t → ∀ a ∈ L,t.keeps 28 (p a) w)
    (hg : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    let v' := (v.after 7 (.plain r) true).after 8 (.plain b) true
    Port p key w L (pairStatus v' f o) (fun e => N*pairWeight v' u f o e) := by
  cases f with
  | none =>
    exact enroll hu hw mid sz nz s (r:=.plain b) (m:=true)
      (fun x hx => ⟨mz x hx,trivial⟩) next o dg hg
  | some t =>
    obtain ⟨rfl,rfl⟩ := df t rfl
    change Paired.History p key w V 8 A v at mid
    change Paired.History p key w Z 9 N v at next
    have before := darkOld old (sz.trans sv) nz (fun x hx => mv x (sz hx))
      (darkOld mid sz nz mz next)
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    have h := t.load hw before le_rfl (by decide) n s (hf t rfl)
    cases o with
    | none => exact t.port (s:=28) (by decide) h (hf t rfl)
    | some c =>
      have z := c.small
      have l := h.cross (k:=32+c.d.val) (r:=c.j) (J:=8) (n:=c.n)
        (by omega) (by omega) (by omega) (Subset.refl _) (hg c rfl)
      rw [show reused (4*7+t.d.val) t.j (N*t.rate u 7 v) =
        N*reused (28+t.d.val) t.j (t.rate u 7 v) by
          change reused (28+t.d.val) _ _ = _
          unfold reused;ring] at l
      exact c.port (s:=32) (by decide) l (hg c rfl)
#print axioms double
end

section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



abbrev Bids (H : Type) := (H → Option Ticket) × (H → Option Ticket)
def pairBox (p : X → Path) (Z : H → Finset X) (w : Path) (o : Bids H) :=
  fun j => (Z j).filter fun x =>
    (∀ t,o.1 j=some t → t.keeps 28 (p x) w) ∧ (∀ t,o.2 j=some t → t.keeps 32 (p x) w)
def accepted (q z : ℕ) (r b : H → Run) (x : Row H 7) (y : Row H 8) (o : Bids H) :=
  approved 28 q z (deficient r 7 x) r o.1 ∧ approved 32 q z (deficient b 8 y) b o.2 ∧
  ∀ j t,o.1 j=some t → b j=.dark
theorem quietNext {a : Path} {t : Ticket} {b : Run} (m : Models a w 32 b)
    (h : t.keeps 28 a w) : b=.dark := by
  obtain ⟨x,l,u,e⟩ := inGroup.hit h
  have sz := size_pos t.j
  have k : markAt a w (28+t.d.val) t.j x := ⟨l,by omega,e⟩
  have sm := t.small
  by_contra d
  obtain ⟨_,lo,hi⟩ := Run.span m.1 d
  exact Run.definite m.1 le_rfl lo (((m.2 _ (lo.trans_le hi)).symm).trans
    (afterSilent k (by omega) (by omega) (by omega : 28+t.d.val < 32+b.first) (by omega)))
def twoPermits (a : H → Path) (w : Path) (q z : ℕ) (x : Row H 7) (y : Row H 8) :=
  permits a w 28 q z (fun d => d ∈ loss a w 7 x) ∧
  permits a w 32 q z (fun d => d ∈ loss a w 8 y)
theorem combo [DecidableEq X] (V : H → Finset X) {r b : H → Run}
    (m : ∀ j,∀ x ∈ V j,Models (p x) w 28 (r j))
    (n : ∀ j,∀ x ∈ V j,Models (p x) w 32 (b j))
    (x : Row H 7) (y : Row H 8) (q z : ℕ) :
    ∃ A : Finset (Bids H),
      (∀ o ∈ A, accepted q z r b x y o) ∧
      (∑ a ∈ Fintype.piFinset V,Masks.ind (twoPermits (p ∘ a) w q z x y) * finalValue w (p ∘ a)) ≤
      ∑ o ∈ A,∑ a ∈ Fintype.piFinset (pairBox p V w o),finalValue w (p ∘ a) := by
  let L := (Fintype.piFinset V).filter fun a => twoPermits (p ∘ a) w q z x y
  have existsPlan (a : ↥L) : ∃ o, accepted q z r b x y o ∧
      a.val ∈ Fintype.piFinset (pairBox p V w o) := by
    obtain ⟨v,e⟩ := mem_filter.mp a.property
    have sub := Fintype.mem_piFinset.mp v
    obtain ⟨f,hf,tf⟩ := approve (a:=p ∘ a.val) (w:=w) (r:=r) x
      (fun j => m j _ (sub j)) e.1
    obtain ⟨o,ho,to1⟩ := approve (a:=p ∘ a.val) (w:=w) (r:=b) y
      (fun j => n j _ (sub j)) e.2
    exact ⟨(f,o),⟨hf,ho,fun j t ht => quietNext (n j _ (sub j)) (tf j t ht).2⟩,
      Fintype.mem_piFinset.mpr fun j => mem_filter.mpr
        ⟨sub j,fun t h => (tf j t h).2,fun t h => (to1 j t h).2⟩⟩
  choose f hf using existsPlan
  let A := univ.image f
  refine ⟨A,?_,?_⟩
  · intro o ho
    obtain ⟨a,_,rfl⟩ := mem_image.mp ho
    exact (hf a).1
  simp only [Masks.ind,ite_mul,one_mul,zero_mul,←sum_filter]
  change (∑ a ∈ L,finalValue w (p ∘ a)) ≤ _
  rw [←sum_attach]
  rw [←sum_fiberwise_of_maps_to (show ∀ a ∈ L.attach,f a ∈ A from
    fun _ _ => mem_image_of_mem f (mem_univ _))]
  apply sum_le_sum
  intro o _
  let B := L.attach.filter (fun a => f a=o)
  rw [←sum_image (f:=fun a => finalValue w (p ∘ a)) (g:=Subtype.val)
    (show Set.InjOn Subtype.val (B : Set ↥L) from Subtype.val_injective.injOn)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => finalNN _ _)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [←(mem_filter.mp hb).2]
  exact (hf b).2
#print axioms combo
end

section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M N A : H → ℚ} {V Z : H → Finset X}
    {r b : H → Run} {T : ℕ → ℕ → ℚ}
def pairCost (g : H → Status) (u : ℕ) (o : Bids H) (T : ℕ → ℕ → ℚ) :=
  amount (fun j => pairWeight (g j) u (o.1 j) (o.2 j))
    (fun j => pairStatus (g j) (o.1 j) (o.2 j)) T
def post (g : H → Status) (r b : H → Run) :=
  plainAfter (plainAfter g 7 r (fun _ => true)) 8 b (fun _ => true)
def pairFunds (u q z : ℕ) (T : ℕ → ℕ → ℚ) (g : H → Status) (r b : H → Run)
    (P : Row H 7 → Row H 8 → ℚ) :=
  ∀ x y,∀ E : Finset (Bids H), (∀ o ∈ E,accepted q z r b x y o) →
    ∑ o ∈ E,pairCost (post g r b) u o T ≤ P x y
theorem pairAvg (a : H → Path) (w : Path) (q z : ℕ) :
    portion a w 7 q z * (portion a w 8 q z * finalValue w a) =
      avg fun x : Row H 7 => avg fun y : Row H 8 =>
        Masks.ind (twoPermits a w q z x y) * finalValue w a := by
  rw [portion,portion,←avgRight]
  apply congrArg avg
  funext x
  rw [←avgRight,←avgTimes]
  apply congrArg avg
  funext y
  unfold Masks.ind twoPermits
  split_ifs <;> simp_all
theorem pairFunded [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty)
    (mv : ∀ j,∀ x ∈ V j,Models (p x) w 28 (r j))
    (mz : ∀ j,∀ x ∈ Z j,Models (p x) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (plainAfter g 7 r (fun _ => true) j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (post g r b j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Row H 7 → Row H 8 → ℚ} (price : pairFunds u q z T g r b P) :
    (∑ a ∈ Fintype.piFinset Z,portion (p ∘ a) w 7 q z *
      (portion (p ∘ a) w 8 q z * finalValue w (p ∘ a))) ≤
      (∏ j,N j)*avg (fun x => avg (P x)) := by
  simp only [pairAvg,←sumAvg8,←avgTimes]
  apply avgMono;intro x
  apply avgMono;intro y
  obtain ⟨E,l,e⟩ := combo (p:=p) (w:=w) Z (r:=r)
    (fun j a ha => mv j a (sz j ha)) mz x y q z
  have nn (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (price x y E l) (prod_nonneg fun j _ => nn j)))
  rw [mul_sum]
  apply sum_le_sum
  intro o ho
  rw [pairCost,←amountScale]
  refine mixedCost hu hw (key:=key) ?_ T cap
  intro j
  exact double hu hw (old j) (sv j) (nv j) (sz j) (nz j) (filter_subset _ _)
    (mv j) (mz j) (mid j) (next j) (o.1 j) (o.2 j)
    (fun t ht => ⟨(l o ho).1.2 j t ht,(l o ho).2.2 j t ht⟩) ((l o ho).2.1.2 j)
    (fun t ht _ hx => (mem_filter.mp hx).2.1 t ht)
    (fun t ht _ hx => (mem_filter.mp hx).2.2 t ht)
#print axioms pairFunded
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}
def middle (g : H → Status) (r : H → Run) :=
  plainAfter g 7 r (fun _ => true)
abbrev Cost2 (H : Type) := (H → Run) → (H → Run) → Row H 7 → Row H 8 → ℚ
def budget2 (g : H → Status) (u q z : ℕ) (T : ℕ → ℕ → ℚ) (P : Cost2 H) :=
  ∀ r ∈ available u 7 g,∀ b ∈ available u 8 (middle g r),pairFunds u q z T g r b (P r b)
def price2 (g : H → Status) (u : ℕ) (P : Cost2 H) :=
  totalFee u 7 g fun r => totalFee u 8 (middle g r) fun b => avg fun x => avg (P r b x)
theorem lastSixteen [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Cost2 H} (price : budget2 g u q z T P)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    {a : Fin 11} (hb : a.val ≤ 6) (d : Fin 4) :
    (∑ x ∈ Fintype.piFinset S,avg (later a d w (p ∘ x))) ≤ (∏ j,M j)*price2 g u P := by
  let f := fun x : H → Path => portion x w 7 q z * (portion x w 8 q z * finalValue w x)
  have low (x) : 0 ≤ f x :=
    mul_nonneg (portionNN ..) (mul_nonneg (portionNN ..) (finalNN ..))
  have pos (r) (hr : r ∈ available u 7 g) (b) (h : b ∈ available u 8 (middle g r)) :
      0 ≤ avg (fun x => avg (P r b x)) := by
    have l (x y) : 0 ≤ P r b x y := by simpa using price r hr b h x y ∅ (by simp)
    exact div_nonneg (sum_nonneg fun x _ =>
      div_nonneg (sum_nonneg fun y _ => l x y) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine le_trans (b:=∑ x ∈ Fintype.piFinset S,f (p ∘ x))
    (sum_le_sum fun _ _ => sixteen hq v hb) ?_
  unfold price2
  refine allRuns hu hw (by decide : 7<11) hp old f _ low ?_ ?_
  · intro r hr
    exact sum_nonneg fun b h => mul_nonneg
      (prod_nonneg fun _ _ => Paired.costPos ..) (pos r hr b h)
  intro r hr V A sv nv mv mid
  refine allRuns hu hw (by decide : 8<11) (fun j x hx => hp j x (sv j hx)) mid f _ low
    (pos r hr) ?_
  intro b h Z N sz nz mz last
  exact pairFunded hu hw old sv nv sz nz mv mz mid last cap (price r hr b h)
#print axioms lastSixteen
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u : ℕ} {key : X → Fin u} {n q z : ℕ} {T : ℕ → ℕ → ℚ}
def value16 (u : ℕ) (mark : Marks H) (P : (H → Status) → Cost2 H) : Amount H :=
  fun g r => let v := afterwards 6 g mark r
             price2 v u (P v)
def value12 (u : ℕ) (mark : Marks H)
    (P : (H → Status) → (H → Run) → Row H 8 → ℚ) : Amount H :=
  fun g r => let v := afterwards 7 g mark r
             totalFee u 8 v fun b => avg (P v b)
theorem bridge16 [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    {P : (Fin n → Status) → Cost2 (Fin n)}
    (price : ∀ g,budget2 g u q z T (P g)) (mark : Marks (Fin n)) (d : Fin 4) :
    Bridge p key w 6 mark (suffixMean n 6 d w) (value16 u mark P) := by
  intro S M g hp old r V N sub ne model nx
  exact lastSixteen hu hw (fun j x hx => hp j x (sub j hx)) nx
    (by simpa using cap) (price (afterwards 6 g mark r)) (by simpa using hq) v (by decide : (6:Fin 11).val ≤ 6) d
theorem bridge12 [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    {P : (Fin n → Status) → (Fin n → Run) → Row (Fin n) 8 → ℚ}
    (price : ∀ g,budget g u q z T (P g)) (mark : Marks (Fin n)) (d : Fin 4) :
    Bridge p key w 7 mark (suffixMean n 7 d w) (value12 u mark P) := by
  intro S M g hp old r V N sub ne model nx
  exact lastTwelve hu hw (fun j x hx => hp j x (sub j hx)) nx
    (by simpa using cap) (price (afterwards 7 g mark r)) (by simpa using hq) v (by decide : (7:Fin 11).val ≤ 7) d
#print axioms bridge12
#print axioms bridge16
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
