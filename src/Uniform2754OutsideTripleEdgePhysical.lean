import Uniform2754OutsideTripleRepairBound
import Uniform2754OutsideTripleMajorSpread
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000
section
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {t q z w : ℕ} {l : ℤ}

omit [Fintype H] in
theorem stays {i : ℕ} {x : ℤ} {a : H} (hi : i < 10) (lo : 0 < x) (up : x < size i)
    (m : f.marker p t i x a) :
    ∃ y : ℤ, 0 ≤ y ∧ y < 1024 ∧ f.atSite 10 (p.pos a (t+10)) y := by
  have e := FrameOf.advanceSite m.2.2 (10-i)
  rw [Nat.add_sub_of_le hi.le] at e
  obtain ⟨u,hu,b,eq⟩ := e
  refine ⟨size (10-i)*x+u-size (9-i),?_,?_,?_⟩
  all_goals interval_cases i <;> norm_num [FrameOf.atSite,Geometry.same,size] at up b eq ⊢ <;> omega

theorem excludedRun [DecidableEq H] (S : Finset H)
    (marks : ∀ a ∈ S, ∃ i x, i < 10 ∧ 0 < x ∧ x < size i ∧ f.marker p t i x a)
    (v : Wave.valid q z) (time : t+10 < 46)
    (h : ∀ x, l ≤ x → x < l+w → f.openSite p t (46-t) 10 x)
    (lo : 0≤l) (hi : l+w ≤ 1024) (hq : Fintype.card H ≤ q) :
    2*w + S.card ≤ Wave.window q z (46-(t+11)) (2*w) + q := by
  let I := Ico l (l+w)
  have opened (x : ℤ) (hx : x ∈ I) := h x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
  choose! y site joined miss using opened
  let demand (d : ℤ × Bool) := step (y d.1) (f.turnBit d.2)
  let D := I ×ˢ (univ : Finset Bool)
  have loc (d) (hd : d ∈ D) : f.atSite 11 (demand d) (2*d.1+d.2.toNat) :=
    f.stepSite (site d.1 (mem_product.mp hd).1) d.2
  have limits (d) (hd : d ∈ D) : 2*l ≤ 2*d.1+(d.2.toNat:ℤ) ∧
      2*d.1+(d.2.toNat:ℤ) < 2*l+2*w := by
    obtain ⟨a,b⟩ := mem_Ico.mp (mem_product.mp hd).1
    have u := bitNat d.2
    unfold bit at u
    omega
  have inj : Set.InjOn demand (↑D) := by
    intro d hd e he eq
    have a := loc _ hd
    rw [eq] at a
    have b := loc _ he
    have c : Geometry.same (2*d.1+d.2.toNat) (2*e.1+e.2.toNat) := Eq.trans (Eq.symm a) b
    have dl := limits _ hd
    have el := limits _ he
    have same : 2*d.1+(d.2.toNat:ℤ) = 2*e.1+e.2.toNat := by
      unfold Geometry.same at c; omega
    apply Prod.ext
    · have u := bitNat d.2; have g := bitNat e.2
      unfold bit at u g; omega
    cases hd : d.2 <;> cases he : e.2 <;> simp [hd,he] at same ⊢ <;> omega
  let a (j : H) := step (p.pos j (t+10)) (!(p.dir j (t+10)))
  let K := Wave.localKnown p f (t+11) 11 (2*l) (2*w)
  have sub : D.image demand ⊆ K ∪ Sᶜ.image a := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    have hI := (mem_product.mp hd).1
    have j := joined d.1 hI
    rw [show 46-t-10 = (46-(t+11))+1 by omega,Contacts.Joined] at j
    rcases j (f.turnBit d.2) with j|⟨u,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,j⟩,_,(limits _ hd).1,
        (limits _ hd).2,loc _ hd⟩)
    refine mem_union_right _ (mem_image.mpr ⟨u,mem_compl.mpr ?_,e⟩)
    intro mem
    obtain ⟨i,x,l',p',u',m⟩ := marks u mem
    obtain ⟨s,s0,s1,sa⟩ := stays l' p' u' m
    let b := f.turnBit (!(p.dir u (t+10)))
    have turn : f.turnBit b = !(p.dir u (t+10)) := by
      unfold b FrameOf.turnBit; split <;> simp
    have z := f.stepSite sa b
    rw [turn,e] at z
    have eq : Geometry.same (2*s+b.toNat) (2*d.1+d.2.toNat) := Eq.trans (Eq.symm z) (loc _ hd)
    have u1 := bitNat b
    have u2 := bitNat d.2
    unfold bit at u1 u2
    have x := limits _ hd
    have ct : 2*s+(b.toNat:ℤ) = 2*d.1+d.2.toNat := by
      rcases lt_trichotomy (2*s+(b.toNat:ℤ)) (2*d.1+d.2.toNat) with r|r|r
      · exact (different r (by omega) eq).elim
      · exact r
      exact (different r (by omega) eq.symm).elim
    have same : s=d.1 := by omega
    rw [same] at sa
    exact miss d.1 hI ⟨u,FrameOf.siteUnique sa (site _ hI)⟩
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn inj,card_product,card_univ,Fintype.card_bool,show I.card=w by simp [I]] at count
  have rem : (Sᶜ.image a).card ≤ Fintype.card H - S.card := by rw [←card_compl S]; exact card_image_le
  have kn : K.card ≤ Wave.window q z (46-(t+11)) (2*w) := by
    have b := Wave.span p f hq v (46-(t+11)) (by omega) 11 (2*l) (2*w)
    rw [show 46-(46-(t+11))=t+11 by omega] at b
    simpa [K] using b
  have u := card_le_univ S
  omega

private theorem max64 : Wave.window 28 Wave.cap28 34 64 ≤ 36 := by decide +kernel

theorem earlyRun {k : Fin 3} {n : ℕ} {r : Ticket} {a : Bucket n} (d : deepAt 0 k n a r)
    (hn : n ≤ 28) (lo : 0≤l) (hi : l+32 ≤ 1024)
    (h : ∀ x, l ≤ x → x < l+32 → (firstFrame k r 0).openSite (Event.tapes k a) 1 45 10 x) :
    False := by
  have check : ∀ n : Fin 29, Wave.window n.val (cap n.val) 35 37 < 37 := by decide +kernel
  obtain ⟨u,i,x,y,ii,low,up,m,c⟩ := Major.windowHit d hn (h:=10) (w:=37) (by decide)
    (check ⟨n,by omega⟩) (by decide) 500 (by decide) (by decide)
  have age := originAge m
  have mid : 0 < x ∧ x < size i := by
    have k' := k.isLt
    have il : 4 ≤ i := by omega
    interval_cases i <;> norm_num [FrameOf.covers,size] at c ⊢ <;> omega
  have z := excludedRun (p:=Event.tapes k a) (t:=1) (w:=32) (l:=l) (f:=firstFrame k r 0) {u}
    (by intro b hb; rw [mem_singleton] at hb; subst b; exact ⟨i,x,ii,mid.1,mid.2,m⟩)
    Wave.valid28 (by decide) h lo hi ((Fintype.card_fin n).le.trans hn)
  rw [card_singleton] at z
  change 2*32+1 ≤ Wave.window 28 Wave.cap28 34 64 + 28 at z
  have b := max64
  omega

#print axioms excludedRun
#print axioms earlyRun
end

open Finset Contacts Batch Repair _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n}
def skip (b : ℕ) (e : Token) := (lower e).toNat-b
def nextPos (e : Token) := min 1024 (reach e)

inductive Chain (k : Fin 3) (r : Ticket) (a : Bucket n) : Finset (Fin n) → ℕ → ℕ → Prop where
  | finish {S b g} : 1024-b ≤ 31 → 1024-b ≤ g → Chain k r a S b g
  | step {S b g e i} : e ∈ tokens → 4 ≤ e.1 → b < nextPos e → skip b e ≤ 31 →
      skip b e ≤ g → i ∈ S → At k 0 r e (a i) →
      Chain k r a (S.erase i) (nextPos e) (g-skip b e) → Chain k r a S b g

def spotted (k : Fin 3) (r : Ticket) (a : Bucket n) (S : Finset (Fin n)) (z : ℤ) :=
  ∃ e ∈ tokens, z < (reach e : ℤ) ∧ lower e ≤ z ∧ ∃ i ∈ S, At k 0 r e (a i)

theorem physicalScan (S : Finset (Fin n)) (b g : ℕ) (hb : b ≤ 1024)
    (lim : ((Ico (b:ℤ) 1024).filter (fun z => ¬spotted k r a S z)).card ≤ g)
    (run : ∀ l : ℤ, b ≤ l → l+32 ≤ 1024 → ∃ z, l ≤ z ∧ z < l+32 ∧ spotted k r a S z) :
    Chain k r a S b g := by
  suffices ∀ m : ℕ, 1024 ≤ b+m → Chain k r a S b g from this 1024 (by omega)
  intro m
  induction m generalizing b g S with
  | zero => intro h; exact .finish (by omega) (by omega)
  | succ m ih =>
    intro h
    let D := (Ico (b:ℤ) 1024).filter (spotted k r a S)
    by_cases ne : D.Nonempty
    · obtain ⟨z,hz,minz⟩ := exists_min_image D id ne
      obtain ⟨u,e,v,top,low,i,w,hit⟩ := mem_filter.mp hz
      obtain ⟨lo,hi⟩ := mem_Ico.mp u
      have least (y : ℤ) (l : b ≤ y) (h : y < z) : ¬spotted k r a S y :=
        fun yes => h.not_ge (minz y (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,h.trans hi⟩,yes⟩))
      have short : z ≤ b+31 := by
        by_contra! h
        obtain ⟨y,l,t,p⟩ := run b le_rfl (by omega)
        exact least y l (by omega) p
      have age := hit.2.1
      have kk := k.isLt
      have gt : b < nextPos e := by unfold nextPos;omega
      have cap : nextPos e ≤ 1024 := min_le_left _ _
      have bounded : nextPos e ≤ reach e := min_le_right _ _
      have free (y : ℤ) (l : nextPos e ≤ y) (uy : y < 1024) (p : spotted k r a S y) :
          spotted k r a (S.erase i) y := by
        obtain ⟨e',v',t',l',i',w',hit'⟩ := p
        have diff : i' ≠ i := by
          rintro rfl
          have eq := Repair.one v v' hit hit'
          rw [←eq] at t'
          unfold nextPos at l
          omega
        exact ⟨e',v',t',l',i',mem_erase.mpr ⟨diff,w'⟩,hit'⟩
      let F := (Ico (nextPos e:ℤ) 1024).filter (fun y => ¬spotted k r a (S.erase i) y)
      have tot : ((Ico (b:ℤ) z) ∪ F).card ≤ g := by
        apply le_trans _ lim
        apply card_le_card
        intro y hy
        rcases mem_union.mp hy with h|h
        · obtain ⟨l,t⟩ := mem_Ico.mp h
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,t.trans hi⟩,least _ l t⟩
        obtain ⟨v,miss⟩ := mem_filter.mp h
        obtain ⟨l,t⟩ := mem_Ico.mp v
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,t⟩,fun p => miss (free y l t p)⟩
      have dis : Disjoint (Ico (b:ℤ) z) F := by
        apply disjoint_left.mpr
        intro y h1 h2
        have x := (mem_Ico.mp h1).2
        have y' := (mem_Ico.mp (mem_filter.mp h2).1).1
        unfold nextPos at y'
        omega
      rw [card_union_of_disjoint dis,Int.card_Ico] at tot
      have cost : skip b e ≤ (z-b).toNat := by unfold skip; omega
      refine .step v (by omega) gt (by omega) (by omega) w hit
        (ih _ _ _ cap (show F.card ≤ g-skip b e by omega) ?_ (by omega))
      intro l hl th
      obtain ⟨y,l',t',p⟩ := run l (by omega) th
      exact ⟨y,l',t',free y (by omega) (by omega) p⟩
    have full : (Ico (b:ℤ) 1024).card ≤ g := by
      apply le_trans _ lim
      exact card_le_card fun z hz => mem_filter.mpr ⟨hz, fun p =>
        ne ⟨z, mem_filter.mpr ⟨hz,p⟩⟩⟩
    rw [Int.card_Ico] at full
    refine .finish ?_ (by omega)
    by_contra! h
    obtain ⟨y,l,t,p⟩ := run b le_rfl (by omega)
    exact ne ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,p⟩⟩


theorem physical (d : deepAt 0 k n a r) (hn : n ≤ 28) :
    Chain k r a univ 0 (Wave.window n (cap n) 35 1024) := by
  let p := Event.tapes k a
  let f := firstFrame k r 0
  have hit (z : ℤ) (e : f.blocked p 1 10 z) : spotted k r a univ z := by
    obtain ⟨i,ii,x,v,mk,cv⟩ := e
    have age := originAge mk
    have nonneg := mk.1
    have lim := mk.2.1
    unfold size at lim
    have eq := Int.toNat_of_nonneg nonneg
    rw [FrameOf.covers,show 10-i-1=9-i by omega] at cv
    refine ⟨(i,x.toNat),(mem_tokens _).mpr ⟨ii,?_⟩,?_,?_,v,mem_univ _,by dsimp;omega,age,?_⟩
    · change x.toNat ≤ 2^i
      exact_mod_cast (eq.le.trans lim)
    · simpa only [reach,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
        Nat.cast_pow,size,eq] using cv.2
    · simpa only [lower,eq] using cv.1
    dsimp only; rw [eq]; exact mk.2.2
  have lim := (forecast n (needTriple k a r d) hn).limits
  apply physicalScan _ _ _ (by decide)
  · apply Wave.vacancies (p:=p) (f:=f) (l:=0) (h:=10) (t:=1) (Fintype.card_fin n).le lim
      (by decide) (by decide) (by decide)
    · simpa using (filter_subset (fun z => ¬spotted k r a univ z) (Ico (0:ℤ) 1024))
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    obtain ⟨s,t⟩ := mem_Ico.mp hd
    exact (firstCone k a r d 10 (by decide) z s t).resolve_left (fun e => hn (hit _ e))
  intro l hl th
  by_contra bad
  apply earlyRun d hn (by omega) th
  intro z zl zu
  exact (firstCone k a r d 10 (by decide) z (by omega) (show z<1024 by omega)).resolve_left
    (fun e => bad ⟨z,zl,zu,hit _ e⟩)

#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
