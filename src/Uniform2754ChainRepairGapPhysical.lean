import Uniform2754HighSourceMarker
import Uniform2754ChainRepairGapAge
import Uniform2754ChainRepairOwnerPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
noncomputable section
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}
open _root_.Alias29.Digest (Ranks Route)

def Separate (x : Ticket) (H : Ticket → Prop) :=
  ∃ R : Ranks → Prop,H=(fun y => Event.owner k y ≠ Event.owner k x ∧ R y.2)

theorem separateTrue (x : Ticket) : Separate k x (fun y => Event.owner k y ≠ Event.owner k x) :=
  ⟨fun _ => True,by simp⟩

theorem rankFactor (P : Ticket → Prop) (R : Ranks → Prop)
    (same : ∀ x y : Ticket,x.1=y.1 → P x=P y) :
    probability (fun x => P x ∧ R x.2) = probability P * probability R := by
  unfold probability
  rw [avgProd,avgProd (A:=_root_.Alias29.Digest.Route) (B:=Ranks),mul_comm _ (avg _),←avgTimes]
  refine congrArg avg (funext fun a => ?_)
  rw [mul_comm,←avgTimes]
  refine congrArg avg (funext fun b => ?_)
  have eq : (fun i => Masks.ind (P (a,i))) = fun _ : Ranks => Masks.ind (P (a,b)) :=
    funext fun i => congrArg Masks.ind (same _ _ rfl)
  rw [eq,avgConst]
  unfold Masks.ind
  split_ifs <;> first | norm_num;done | tauto
theorem offRank (i : ℕ) (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (untouched : ∀ a ∈ s, Separate k x (H a))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ s, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (degreeScale k.val (i+1)/2048)^s.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let q := degreeScale k.val (i+1)/2048
  have each (a : Fin n) (ha : a∈s) :
      probability (fun y => H a y ∧ P a y) ≤ probability (H a) * q := by
    obtain ⟨R,e⟩ := untouched a ha; rw [e]
    obtain ⟨l,u,h⟩ := valid a ha
    let B := fun y => Event.owner k y ≠ Event.owner k x
    rw [show (fun y => (Event.owner k y ≠ Event.owner k x ∧ R y.2) ∧ P a y) =
      fun y => (B y ∧ P a y) ∧ R y.2 by ext;unfold B;tauto,
      rankFactor _ R (by rintro ⟨b,m⟩ ⟨c,v⟩ (e : b=c);subst c;rfl),
      rankFactor _ R (by rintro ⟨b,m⟩ ⟨c,v⟩ (e : b=c);subst c;rfl),mul_right_comm (probability B)]
    exact mul_le_mul_of_nonneg_right (offMarker k i x (z a) l u h) (probNN _)
  have g := historyHit s s (Subset.refl _) H P (fun _ => q) each
  rw [prod_const] at g
  refine le_trans ?_ g
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
end
noncomputable section
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Listed {H : Type} (f : FrameOf) (p : Tapes H) (t h : ℕ) (xs : List (Cover.Mark H)) :=
  ∀ z∈xs,(z.i<h ∧ f.marker p t z.i z.x z.key)

section
variable {H : Type} {w : Path} {p : Tapes H} {i : ℕ}

def feeProduct (w : Path) (p : Tapes H) (i : ℕ) (xs : List (Cover.Mark H)) :=
  ∀ (s : Finset H) (z : H → Cover.Mark H) (r : H → ℕ) (d : H → ℤ) (inner : H),
    (∀ a ∈ s, z a ∈ xs ∧ (z a).key=a) →
    (∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4) →
    (∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a)) →
    (∀ a ∈ s, r a=i+1 → d a=1 → a=inner) →
    (∏ a ∈ s, 2^(11-(i+1-r a+(z a).i))) ≤
      (∏ a ∈ s, tagFee (i+1) (r a) (d a)) * (2)

theorem once {height : ℕ} {xs : List (Cover.Mark H)}
    (e : Listed (siblingFrame w i) p (i+1) height xs) (_hh : height≤11) :
    feeProduct w p i xs := by
  intro s z r d inner marks valid site unique
  let : DecidableEq H := Classical.typeDecidableEq H
  let g := 2
  have all (a : H) (ha : a ∈ s) : 2^(11-(i+1-r a+(z a).i)) ≤
      (tagFee (i+1) (r a) (d a)) * (if a=inner then g else 1) := by
    obtain ⟨mem,key⟩ := marks a ha
    obtain ⟨pos,time,lo,hi⟩ := valid a ha
    have start : (releaseFrame w i (r a)).atSite 0 (p.pos (z a).key (r a)) (d a) := by
      rw [key]
      exact site a ha
    by_cases q : a=inner
    · rw [if_pos q]
      have m := (e _ mem).2
      obtain ⟨h,b,last,t⟩ := physicalRelease time start m
      rcases tagFees lo hi pos time b last t with good | ⟨_,dd,jj,v,k⟩
      · unfold g;omega
      rw [v,dd,tagFee,if_neg (by decide),k]
      decide
    rw [if_neg q,mul_one]
    have m := (e _ mem).2
    obtain ⟨h,b,last,t⟩ := physicalRelease time start m
    rcases tagFees lo hi pos time b last t with good | ⟨u,v,_⟩
    · exact good
    exact (q (unique a ha u v)).elim
  have bound := prod_le_prod (fun _ _ => Nat.zero_le _) all
  rw [prod_mul_distrib,prod_ite_eq'] at bound
  refine bound.trans (Nat.mul_le_mul_left _ ?_)
  dsimp only [g]
  split_ifs <;> decide


end

section
variable (k : Fin 3) {n i : ℕ} {w : Path} {p : Tapes (Fin n)}
    {height : ℕ} {xs : List (Cover.Mark (Fin n))}

theorem assigned (e : Listed (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (s : Finset (Fin n)) (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ s, z a ∈ xs ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner)
    (bounds : ∀ a ∈ s, i+1+(z a).i≤44)
    (stable : ∀ a ∈ s, stableUntil k (r a) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧ ∀ a ∈ s, matchesAt k w i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ s, tagFee (i+1) (r a) (d a) : ℕ) : ℚ) *
        (2) / 2048^s.card) := by
  let P := fun a => matchesAt k w i (z a)
  let raw := fun a => (2:ℚ)^(11-(i+1-r a+(z a).i))/2048
  have hit (a : Fin n) (ha : a∈s) :
      probability (fun x => H a x ∧ P a x) ≤ probability (H a) * raw a := by
    have hm := (e _ (marks a ha).1).2.2.2
    have le := (valid a ha).2.1
    have m := releasedPoint k (r:=r a) (bounds a ha)
      (p.pos (z a).key (i+1+(z a).i)) (H a) (stable a ha)
    rw [show i+1+(z a).i-r a=i+1-r a+(z a).i by omega] at m
    exact le_trans (probMono (fun _ h => ⟨h.1,samePoint h.2 hm⟩)) m
  refine le_trans ?_ ((historyHit s s (Subset.refl _) H P raw hit).trans ?_)
  · apply probMono
    exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  simp only [raw,prod_div_distrib,prod_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := once e hh s z r d inner marks valid site unique
  exact_mod_cast g

end

section
theorem transfer (k : Fin 3) {n i height : ℕ} {xs : List (Cover.Mark (Fin n))}
    {p : Tapes (Fin n)} (x : Ticket)
    (e : Listed (firstFrame k x i) p (i+1) height xs) (hh : height≤11)
    (R U C : Finset (Fin n)) (d₁ : Disjoint U R) (d₂ : Disjoint C (R ∪ U))
    (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs ∧ (z a).key=a)
    (bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤44)
    (valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner)
    (stable : ∀ a ∈ R, stableUntil k (r a) (i+1+(z a).i) (H a))
    (untouched : ∀ a ∈ U, Separate k x (H a))
    (center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (stay : ∀ a ∈ C, stableUntil k (i+1) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ R ∪ U ∪ C, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ R, tagFee (i+1) (r a) (d a) : ℕ) : ℚ) *
        (2) / 2048^R.card) *
        (degreeScale k.val (i+1)/2048)^U.card * (2/2048)^C.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let G := includeHits H P R
  let J := includeHits G P U
  have left (a : Fin n) (h : a∈R) : a ∈ R ∪ U ∪ C :=
    mem_union_left _ (mem_union_left _ h)
  have right (a : Fin n) (h : a∈U) : a ∈ R ∪ U ∪ C :=
    mem_union_left _ (mem_union_right _ h)
  have shape (a : Fin n) (h : a∈R ∪ U ∪ C) :
      0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44 := by
    have m := (e _ (marks a h).1).2
    exact ⟨m.1,m.2.1,bounds a h⟩
  have first := assigned k (w:=Event.path k x) (i:=i) e hh R z r d inner H
    (fun a h => marks a (left a h)) valid site unique (fun a h => bounds a (left a h)) stable
  have second := offRank k i x U z G (fun a h => by
    unfold G;rw [unchanged (P:=P) (H:=H) (Finset.disjoint_left.mp d₁ h)]
    exact untouched a h)
    (fun a h => shape a (right a h))
  have keep (a : Fin n) (h : a∈C) : J a=H a := by
    have v := Finset.disjoint_left.mp d₂ h
    exact (unchanged (H:=G) (P:=P) (s:=U) (fun hu => v (mem_union_right _ hu))).trans
      (unchanged (H:=H) (P:=P) (s:=R) (fun hr => v (mem_union_left _ hr)))
  have third := centerAssignments k (i:=i) x C z J (by
    intro a h
    rw [keep a h]
    exact center a h) (fun a h => shape a (mem_union_right _ h)) (by
      intro a h
      rw [keep a h]
      exact stay a h)
  have nn : 0 ≤ degreeScale k.val (i+1) := le_trans (by norm_num : (0:ℚ)≤1) (le_max_left ..)
  have e₁ : history G = (fun b : Bucket n => history H b ∧
      ∀ a ∈ R, matchesAt k (Event.path k x) i (z a) (b a)) := included H P R
  have e₂ : history J = (fun b : Bucket n => history G b ∧
      ∀ a ∈ U, matchesAt k (Event.path k x) i (z a) (b a)) := included G P U
  rw [←e₁] at first
  rw [←e₂] at second
  refine le_trans ?_ (third.trans (mul_le_mul_of_nonneg_right
    (second.trans (mul_le_mul_of_nonneg_right first
      (pow_nonneg (div_nonneg nn (by norm_num : (0:ℚ)≤2048)) _)))
    (by positivity : (0:ℚ)≤(2/2048)^C.card)))
  apply probMono
  intro b h
  refine ⟨?_,fun a ha => h.2 a (mem_union_right _ ha)⟩
  rw [e₂,e₁]
  exact ⟨⟨h.1,fun a ha => h.2 a (left a ha)⟩,fun a ha => h.2 a (right a ha)⟩

end

section
variable {k : Fin 3} {n i m : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

structure Description (k : Fin 3) (n i m : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop)
    (rates : Fin n → ℚ) (T : Finset (Fin n)) (A : Bucket n → Prop) where
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  z : Fin n → Cover.Mark (Fin n)
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  height : ℕ
  p : Tapes (Fin n)
  xs : List (Cover.Mark (Fin n))
  size : xs.length=m
  validCover : Listed (firstFrame k x i) p (i+1) height xs
  cap : height≤11
  split : T=R ∪ U ∪ C
  left : Disjoint U R
  right : Disjoint C (R ∪ U)
  marks : ∀ a ∈ R ∪ U ∪ C, z a ∈ xs ∧ (z a).key=a
  bounds : ∀ a ∈ R ∪ U ∪ C, i+1+(z a).i≤44
  valid : ∀ a ∈ R, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4
  site : ∀ a ∈ R, (releaseFrame (Event.path k x) i (r a)).atSite 0 (p.pos a (r a)) (d a)
  unique : ∀ a ∈ R, r a=i+1 → d a=1 → a=inner
  stable : ∀ a ∈ R, stableUntil k (r a) (i+1+(z a).i) (H a)
  untouched : ∀ a ∈ U, Separate k x (H a)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1)
  stay : ∀ a ∈ C, stableUntil k (i+1) (i+1+(z a).i) (H a)
  covered : ∀ b, A b → history H b ∧ ∀ a ∈ T, matchesAt k (Event.path k x) i (z a) (b a)
  priced : ∀ a ∈ T, tagRate i U C r d a ≤ rates a

theorem descriptionCost (v : Description k n i m x H rates T A) :
    probability A ≤ probability (history H) * 2 *
      ∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048) := by
  let g := degreeScale k.val (i+1)
  have one : 1≤g := le_max_left ..
  have nn : 0≤g := by linarith
  have fee := priceTags i v.R v.U v.C v.left v.right v.r v.d g one
  rw [←v.split] at fee
  have up := transfer k x v.validCover v.cap v.R v.U v.C v.left v.right v.z v.r v.d v.inner H
    v.marks v.bounds v.valid v.site v.unique v.stable v.untouched v.center v.stay
  rw [←v.split] at up
  have pos : 0 ≤ (2:ℚ) := by norm_num
  refine (probMono v.covered).trans (up.trans ?_)
  have hi : (∏ a ∈ T, tagRate i v.U v.C v.r v.d a * (g/2048)) ≤
      ∏ a ∈ T, rates a * (g/2048) := by
    apply prod_le_prod
    · intro a _
      unfold tagRate
      split_ifs <;> positivity
    intro a ha
    exact mul_le_mul_of_nonneg_right (v.priced a ha) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee.trans hi) (mul_nonneg (probNN _) pos))
  dsimp only [g]
  exact le_of_eq (by ring)


end

section
variable {k : Fin 3} {n i m : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

theorem descriptionContinued (v : Description k n i m x H rates T A)
    (ss : Fin n → List Stop)
    (exposed : ∀ a ∈ T, Exposed k (i+1+(v.z a).i) (H a))
    (ok : ∀ a ∈ T, legal (i+1+(v.z a).i) (ss a)) :
    probability (fun b : Bucket n => A b ∧ ∀ a ∈ T, meetsStops k (ss a) (b a)) ≤
      probability (history H) * 2 *
      (∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048)) *
      ∏ a ∈ T, chainPrice (i+1+(v.z a).i) (ss a) := by
  let P := fun a => matchesAt k (Event.path k x) i (v.z a)
  let G := includeHits H P T
  let times := fun a => i+1+(v.z a).i
  have sub (b : Bucket n) : A b → history G b := by
    dsimp only [G]
    rw [included]
    exact v.covered b
  let u : Description k n i m x H rates T (history G) :=
    { v with covered := fun b h => by rw [included] at h;exact h }
  have openAfter (a : Fin n) (ha : a∈T) : Exposed k (times a) (G a) := by
    intro t ht w y b e
    refine ⟨exposed a ha t ht w y b e.1,?_⟩
    intro q
    have hh := v.bounds a (v.split ▸ ha)
    have site := exposedSite k (hh.trans (by decide)) ((Event.path k y).site (times a)) t ht w y b rfl
    unfold P matchesAt
    rw [site]
    exact e.2 q
  refine le_trans ?_ ((continued k G T times ss openAfter ok).trans
    (mul_le_mul_of_nonneg_right (descriptionCost u) (prod_nonneg fun _ _ => chainNN _ _)))
  exact probMono (fun b h => ⟨sub b h.1,h.2⟩)

end

section
variable {H : Type} [DecidableEq H] {xs : List (Cover.Mark H)} {f : FrameOf} {p : Tapes H} {t h : ℕ}

theorem atMostTwo (e : Listed f p t h xs) (hh : h≤11)
    (a : H) (ha : a∈owners xs) (m : Cover.Mark H) (hm : m ∈ xs) (key : m.key=a) :
    m=heads xs a ∨
      (returns xs a ∧ m.i=10 ∧ ((heads xs a).x=0 ∨ (heads xs a).x=size (heads xs a).i)) := by
  obtain ⟨inH,kh,sm⟩ := headSpec a ha
  have a₁ := (e _ inH).2
  have b := (e _ hm) 
  have hi : m.i<h := b.1
  have b₁ := b.2
  rw [key] at b₁
  rw [kh] at a₁
  rcases (sm m hm key).eq_or_lt with q|q
  · rw [q] at a₁
    have u := Cover.sameTime a₁ b₁ (by omega)
    left
    have eqMark (z w : Cover.Mark H) (i : z.i=w.i) (x : z.x=w.x) (k : z.key=w.key) : z=w := by
      cases z;cases w;simp_all
    exact eqMark _ _ q.symm u.symm (key.trans kh.symm)
  exact Or.inr ⟨⟨m,hm,key,q⟩,Cover.reuse a₁ b₁ q (by omega)⟩


end

section
variable {n i h : ℕ} {xs : List (Cover.Mark (Fin n))} {w : Path} {p : Tapes (Fin n)}

theorem stopsOK (e : Listed (siblingFrame w i) p (i+1) h xs) (hh : h≤11)
    (last : i+h≤46) (a : Fin n) :
    legal (i+1+(heads xs a).i) (laterStops p i xs a) := by
  by_cases r : returns xs a
  · have earlier : (heads xs a).i<10 ∧ h=11 := by
      obtain ⟨z,m,g,q⟩ := r
      have j := (e _ m).1
      have o := owns m
      rw [g] at o
      rcases atMostTwo e hh a o z m g with d|⟨_,late,_⟩
      · rw [d] at q;omega
      omega
    simp [legal,laterStops,r,Stop.valid]
    omega
  simp [legal,laterStops,r]

theorem shapeIff (k : Fin 3) (b : Bucket n)
    (e : Listed (siblingFrame w i) p (i+1) h xs) (hh : h≤11) :
    shape k w i xs b ↔
      (∀ a ∈ owners xs, matchesAt k w i (heads xs a) (b a)) ∧
      ∀ a ∈ owners xs, meetsStops k (laterStops p i xs a) (b a) := by
  constructor
  · intro cover
    constructor
    · intro a ha
      obtain ⟨m,l,_⟩ := headSpec a ha
      have u := cover _ m
      rw [l] at u
      exact u
    intro a ha
    by_cases r : returns xs a
    · rw [laterStops,if_pos r]
      obtain ⟨z,m,key,q⟩ := r
      have t := cover _ m
      have v := (e _ m).2.2.2
      have site := samePoint t v
      rcases atMostTwo e hh a ha z m key with eq|⟨_,late,_⟩
      · rw [eq] at q;omega
      rw [key,late] at site
      simp [meetsStops,site]
    simp [laterStops,r,meetsStops]
  rintro ⟨first,next⟩ z m
  have a := owns m
  rcases atMostTwo e hh z.key a z m rfl with eq|⟨r,late,_⟩
  · have b := first z.key a
    rw [←eq] at b
    exact b
  have q := next z.key a
  rw [laterStops,if_pos r] at q
  have site := (q _ List.mem_cons_self).1
  have v := (e _ m).2.2.2
  unfold matchesAt
  rw [late,site]
  rw [late] at v
  exact v

end

section
variable {k : Fin 3} {n i m h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {A : Bucket n → Prop} {xs : List (Cover.Mark (Fin n))} {p : Tapes (Fin n)}

theorem shapePrice (v : Description k n i m x H rates (owners xs) A)
    (e : Listed (firstFrame k x i) p (i+1) h xs)
    (hh : h≤11) (last : i+h≤46)
    (z : ∀ a ∈ owners xs, v.z a=heads xs a)
    (exposed : ∀ a ∈ owners xs, Exposed k (i+1+(heads xs a).i) (H a)) :
    probability (fun b : Bucket n => A b ∧ shape k (Event.path k x) i xs b) ≤
      probability (history H) * 2 *
      (∏ a ∈ owners xs, rates a * (degreeScale k.val (i+1)/2048)) * returnPrice xs := by
  have ok (a : Fin n) (ha : a∈owners xs) :
      legal (i+1+(v.z a).i) (laterStops p i xs a) := by
    rw [z a ha]
    exact stopsOK (w:=Event.path k x) (i:=i) e hh last a
  have bound := descriptionContinued v (laterStops p i xs)
    (fun a ha => by rw [z a ha];exact exposed a ha) ok
  have eq : (∏ a ∈ owners xs, chainPrice (i+1+(v.z a).i) (laterStops p i xs a)) =
      returnPrice xs := by
    apply prod_congr rfl
    intro a ha
    rw [z a ha,stopCost]
  rw [eq] at bound
  refine le_trans ?_ bound
  apply probMono
  exact fun b g => ⟨g.1,((shapeIff (w:=Event.path k x) (i:=i) k b e hh).mp g.2).2⟩


end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
