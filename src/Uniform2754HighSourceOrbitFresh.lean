import Alias29ContactsReturn
import Uniform2754HighSourceOrbitInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

section
set_option maxHeartbeats 1600000
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
def apart (a w : Site) (r : ℤ) := closeTo a w r ∧ a≠w
def offset (a w : Site) (d : ℤ) := Geometry.same ((a.val:ℤ)-w.val) d
def outer (a w : Site) := offset a w 1023 ∨ offset a w (-1023)
def leave (a w : Site) := apart a w 2 ∨ outer a w

theorem miss {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (b c : Bool) :
    step a b≠step w c := by
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := h
  intro hit
  exact aliasSeparated (aliasNeeded ne hit) (Eq.symm e : Geometry.same d ((a.val:ℤ)-w.val))
    (by omega) (by omega)

theorem spread {a w : Site} {r : ℤ} (h : apart a w r) (bound : r≤511) (b c : Bool) :
    apart (step a b) (step w c) (2*r+1) :=
  ⟨nearChild h.1 b c,miss h (by omega) b c⟩

theorem outerApart {a w : Site} (h : outer a w) : apart a w 1023 := by
  refine ⟨?_,?_⟩
  · rcases h with h|h
    · exact ⟨1023,by decide,by decide,h⟩
    exact ⟨-1023,by decide,by decide,h⟩
  rintro rfl
  simp [outer,offset,Geometry.same] at h

theorem away {a w : Site} (h : outer a w) (b c : Bool) :
    apart (step a b) (step w c) 4 := by
  have ap := outerApart h
  unfold outer offset Geometry.same at h
  have h' : Geometry.same ((a.val:ℤ)*2-2*w.val) (-3) ∨
      Geometry.same ((a.val:ℤ)*2-2*w.val) 3 := by unfold Geometry.same;omega
  obtain ⟨s,d,p⟩ : ∃ s : ℤ,(s = -3 ∨ s=3) ∧ Geometry.same ((a.val:ℤ)*2-2*w.val) s :=
    h'.elim (fun e => ⟨-3,Or.inl rfl,e⟩) (fun e => ⟨3,Or.inr rfl,e⟩)
  constructor
  · refine ⟨s+b.toNat-c.toNat,?_,?_,?_⟩
    · cases b <;> cases c <;> simp <;> omega
    · cases b <;> cases c <;> simp <;> omega
    unfold Geometry.same at *
    simp only [step]
    omega
  exact miss ap le_rfl b c

theorem rise {a w : Site} (h : leave a w) (b c : Bool) :
    apart (step a b) (step w c) 5 := by
  rcases h with h|h
  · exact spread h (by decide) b c
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := away h b c
  exact ⟨⟨d,by omega,by omega,e⟩,ne⟩

variable {a w : Path} {r : ℤ} {j : ℕ}
theorem distance (h : apart (a.site j) (w.site j) r) (d : ℕ)
    (small : (r+1)*size d≤1024) :
    apart (a.site (j+d)) (w.site (j+d)) ((r+1)*size d-1) := by
  induction d with
  | zero => simpa [size] using h
  | succ d ih =>
    rw [size_succ,←mul_assoc,mul_comm (r+1) 2,mul_assoc] at small
    rw [←Nat.add_assoc,Path.follows,Path.follows,size_succ,
      show (r+1)*(2*size d)-1=2*((r+1)*size d-1)+1 by ring]
    exact spread (ih (by omega)) (by omega) _ _

theorem noPair {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (c : Bool) :
    ¬Pair a (step w c) := by
  rintro (f|f)
  · exact miss h small _ _ f.symm
  exact miss h small _ _ f.symm

theorem shortDistance (h : leave (a.site j) (w.site j)) (d : ℕ) (small : d≤7) :
    apart (a.site (j+1+d)) (w.site (j+1+d)) (6*size d-1) := by
  have z : apart (a.site (j+1)) (w.site (j+1)) 5 := by
    rw [Path.follows,Path.follows]
    exact rise h _ _
  exact distance z d (by interval_cases d <;> decide)
end

variable (a w : Path)
def ready (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ leave (a.site j) (w.site j)
def narrow (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ apart (a.site j) (w.site j) 1

theorem nearReady {t j : ℕ} {r : ℤ} (h : closeTo (a.site j) (w.site j) r)
    (low : 1≤j) (top : j≤t) (small : r≤2) (last : a.site t≠w.site t) :
    ready a w t := by
  induction t,top using Nat.le_induction with
  | base =>
    obtain ⟨d,l,u,m⟩ := h
    exact ⟨j,low,le_rfl,Or.inl ⟨⟨d,by omega,by omega,m⟩,last⟩⟩
  | succ t le ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,Or.inl ⟨?_,last⟩⟩
      rw [Path.follows,Path.follows,eq]
      obtain ⟨d,l,u,m⟩ := nearChild (samePoint (w.site t)) (a.dir t) (w.dir t)
      exact ⟨d,by omega,by omega,m⟩
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem ownerNarrow {t : ℕ} (start : a.site 0=w.site 0) (stop : a.site t≠w.site t) :
    narrow a w t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,?_,stop⟩
      rw [Path.follows,Path.follows,eq]
      exact nearChild (samePoint (w.site t)) _ _
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem directNarrow {j t : ℕ} (visit : a.site (j+1)=Sibling w j) (le : j<t) :
    narrow a w t := by
  refine ⟨j+1,by omega,by omega,?_,?_⟩
  · rw [visit,Sibling,Path.follows]
    exact nearChild (samePoint (w.site j)) _ _
  rw [visit,Sibling,Path.follows]
  exact (stepDiff _ _).symm

theorem siblingDiff (j : ℕ) :
    offset (w.site (j+1)) (Sibling w j) (2*(w.dir j).toNat-1) := by
  rw [Path.follows,Sibling]
  unfold offset Geometry.same
  cases b : w.dir j <;> simp [step] <;> omega

theorem narrowReady {t : ℕ} (h : narrow a w t) : ready a w t := by
  obtain ⟨j,p,q,⟨d,l,u,m⟩,ne⟩ := h
  exact ⟨j,p,q,Or.inl ⟨⟨d,by omega,by omega,m⟩,ne⟩⟩

theorem sameSibling {j : ℕ} (h : Sibling a j=Sibling w j) :
    closeTo (a.site (j+1)) (w.site (j+1)) 2 := by
  refine ⟨2*((a.dir j).toNat:ℤ)-2*(w.dir j).toNat,?_,?_,?_⟩
  · cases a.dir j <;> cases w.dir j <;> decide
  · cases a.dir j <;> cases w.dir j <;> decide
  have u := siblingDiff a j
  have v := siblingDiff w j
  rw [h] at u
  unfold offset Geometry.same at *
  omega

theorem pairReady {j t : ℕ} {c : Bool} (h : Pair (a.site (j+1)) (step (Sibling w j) c))
    (le : j+1<t) (last : a.site t≠w.site t) : ready a w t := by
  by_cases eq : a.site (j+1)=Sibling w j
  · exact narrowReady a w (directNarrow a w eq (by omega))
  have al : AliasSite (a.site (j+1)) (Sibling w j) := by
    rcases h with h|h <;> exact aliasNeeded eq h.symm
  have diff : outer (a.site (j+1)) (w.site (j+1)) ∨ AliasSite (a.site (j+1)) (w.site (j+1)) := by
    have d := siblingDiff w j
    clear h eq last le
    unfold AliasSite outer offset Geometry.same at *
    cases e : w.dir j <;> rw [e] at d <;> simp only [Bool.toNat_true,Bool.toNat_false] at d <;> omega
  rcases diff with h|h
  · exact ⟨j+1,by omega,le.le,Or.inr h⟩
  apply nearReady a w (j:=j+1+1) (r:=2) _ (by omega) le le_rfl last
  rw [Path.follows a (j+1),Path.follows w (j+1)]
  rcases h with h|h
  · refine ⟨-1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    unfold Geometry.same at *
    simp only [step]
    omega
  refine ⟨1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  unfold Geometry.same at *
  simp only [step]
  omega
end

variable {a w : Path} {j t : ℕ}

theorem apart2 (p : apart (a.site j) (w.site j) 1) :
    leave (a.site j) (w.site j) := by
  obtain ⟨⟨d,l,u,z⟩,n⟩ := p
  exact Or.inl ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem departed (p : leave (a.site j) (w.site j)) (le : j≤t) (hi : t<j+9) :
    apart (a.site t) (w.site t) 1023 := by
  rcases le.eq_or_lt with e|e
  · subst t
    rcases p with h|h
    · obtain ⟨⟨d,l,u,z⟩,n⟩ := h
      exact ⟨⟨d,by omega,by omega,z⟩,n⟩
    exact outerApart h
  have u : t-(j+1)≤7 := by omega
  have q := size_mono u
  change _ ≤ 128 at q
  have h := shortDistance p (t-(j+1)) u
  rw [Nat.add_sub_of_le e] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem stillNarrow (p : apart (a.site j) (w.site j) 1) (le : j≤t) (hi : t<j+10) :
    apart (a.site t) (w.site t) 1023 := by
  have u : t-j≤9 := by omega
  have q := size_mono u
  change _ ≤ 512 at q
  have h := distance p (t-j) (by omega)
  rw [Nat.add_sub_of_le le] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem escape (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    a.site (t+1)≠Sibling w t ∧ Sibling a t≠Sibling w t ∧
      ∀ c,¬Pair (a.site (t+1)) (step (Sibling w t) c) := by
  have z := departed p le (show t<j+9 by omega)
  rw [Path.follows,Sibling,Sibling]
  refine ⟨miss z le_rfl _ _,miss z le_rfl _ _,?_⟩
  intro c
  rcases le.eq_or_lt with h|h
  · subst t
    exact noPair (rise p _ _) (by decide) c
  have u : t-(j+1)≤5 := by omega
  have q := size_mono u
  change _ ≤ 32 at q
  have e := shortDistance p (t-(j+1)) (by omega)
  rw [Nat.add_sub_of_le h] at e
  exact noPair (spread e (by omega) _ _) (by omega) c

theorem neverVisit (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    ¬(a.site (t+1)=Sibling w t) := (escape p low le hi).1
end

variable (k : Fin 3) (i : ℕ) (y x : Ticket)

def internal :=
  Event.owner k x=Event.owner k y ∨
    ∃ t, t<8 ∧ (Event.path k x).site (t+1)=Sibling (Event.path k y) t

def units : ℕ := if internal k y x then 2 else 4

theorem sharedNarrow (h : internal k y x) (stop : ¬survivor k y x) :
    narrow (Event.path k x) (Event.path k y) 8 := by
  rcases h with h|⟨t,l,h⟩
  · apply ownerNarrow _ _ _ stop
    have e := congrArg Fin.val h;exact Fin.ext e
  exact directNarrow _ _ h l

theorem eligible (early : i<8) (stop : ¬survivor k y x) (busy : ¬quiet k i y x) :
    ready (Event.path k x) (Event.path k y) 8 := by
  by_contra h
  have cold : ¬internal k y x := fun e => h (narrowReady _ _ (sharedNarrow k y x e stop))
  apply busy
  refine ⟨fun e => cold (Or.inl e),stop,?_⟩
  funext t
  have ns : ¬send k y t.val x := by
    rintro (v|⟨v,_⟩)
    · exact cold (Or.inr ⟨t.val,by omega,v⟩)
    exact h (nearReady _ _ (sameSibling _ _ v) (by omega) (by omega) le_rfl stop)
  by_cases m : t.val=i
  · simp [signature,m,silent,m ▸ ns]
  have nc (c : Bool) : ¬childHit k y t.val c x := by
    rintro (v|v)
    · exact ns v
    exact h (pairReady _ _ v (by omega) stop)
  simp [signature,m,PriorMask.signature,silent,ns,nc]
end

variable (k : Fin 3) (i : ℕ) (y x : Ticket) {n j z : ℕ} (b : Bits n)

theorem beforeSibling {t : ℕ} (early : t<8) (le : t < z) :
    Sibling (Event.path k (Wide.replace x z b)) t=Sibling (Event.path k x) t := by
  rw [Sibling,Sibling,Wide.start k x z b le.le (by omega)]
  exact congrArg (fun q => step _ (!q)) (Wide.before x z b le (by omega))

theorem preserve (early : i<8) (l : 1≤j) (hi : j≤8) (stop : j ≤ z)
    (p : leave ((Event.path k x).site j) ((Event.path k y).site j)) :
    let a := Wide.replace x z b
    (signature k i y a=signature k i y x) ∧ ¬survivor k y a ∧
      (quiet k i y a ↔ quiet k i y x) ∧ (internal k y a ↔ internal k y x) := by
  let a := Wide.replace x z b
  have g : leave ((Event.path k a).site j) ((Event.path k y).site j) := by
    unfold a
    rw [Wide.start k x z b stop (by omega)]
    exact p
  have visit (t : ℕ) (h : t<8) :
      (Event.path k a).site (t+1)=Sibling (Event.path k y) t ↔
      (Event.path k x).site (t+1)=Sibling (Event.path k y) t := by
    by_cases m : t<j
    · unfold a
      rw [Wide.start k x z b (by omega : t+1≤z) (by omega)]
    simp [neverVisit p l (by omega : j≤t) h,neverVisit g l (by omega : j≤t) h]
  have eq : signature k i y a=signature k i y x := by
    funext t
    have u : t.val<8 := by omega
    unfold signature PriorMask.signature
    by_cases m : t.val<j
    · have s := beforeSibling k x (z:=z) b u (by omega : t.val < z)
      have d : Event.digits a=Event.digits x := by unfold Event.digits a;rw [Wide.ranks]
      have v : (Event.path k a).site (t.val+1)=(Event.path k x).site (t.val+1) :=
        Wide.start _ _ _ _ (by omega) (by omega)
      change Sibling (Event.path k a) _=_ at s
      split
      next e => simp only [Prod.mk.injEq,decide_eq_decide];simpa [←e,send,v,s,d]
      simp only [Prod.mk.injEq,decide_eq_decide];simp [childHit,send,v,s,d]
    obtain ⟨f,r,o⟩ := escape p l (by omega : j≤t.val) u
    obtain ⟨f',r',o'⟩ := escape g l (by omega : j≤t.val) u
    split
    next e => rw [←e];simp [send,f,r,f',r']
    simp [childHit,send,f,r,o,f',r',o']
  have own : Event.owner k a=Event.owner k x := by
    apply Fin.ext
    change a.1.1.val%Event.width k=x.1.1.val%Event.width k
    unfold a
    rw [Wide.owner]
  have f : ¬survivor k y a := (departed g hi (by omega)).2
  have r : ¬survivor k y x := (departed p hi (by omega)).2
  refine ⟨eq,f,?_,?_⟩
  · change quiet k i y a ↔ _
    unfold quiet
    rw [eq,own]
    unfold survivor at f r
    exact and_congr Iff.rfl (and_congr (iff_of_true f r) Iff.rfl)
  change internal k y a ↔ _
  unfold internal
  rw [own]
  exact or_congr Iff.rfl (exists_congr fun t => and_congr_right (visit t))
end

variable (k : Fin 3) (i : ℕ) (y : Ticket) (key : Key i) (v : Slot) (hot : Bool)

def target :=
  18≤v.t ∨ ∃ w : Path,(∀ j,j≤8 → w.site j=(Event.path k y).site j) ∧ ∃ c, Pair v.u (step (w.site v.t) c)

def span (hot : Bool) := if hot then 10 else 9
def rate (hot : Bool) := if hot then 2 else 4
def escaped (hot : Bool) (a w : Site) := if hot then apart a w 1 else leave a w
def lane (x : Ticket) :=
  x ∈ live k i y key ∧ (internal k y x ↔ hot=true)
def fresh (x : Ticket) :=
  lane k i y key hot x ∧ ∃ j,1 ≤ j ∧ j≤8 ∧ j+span hot≤v.t ∧
    escaped hot ((Event.path k x).site j) ((Event.path k y).site j)

theorem hitFresh (early : i<8) (lo : 8≤v.t) (good : target k y v) (x : Ticket)
    (h : lane k i y key hot x) (s : v.hit k x) : fresh k i y key v hot x := by
  unfold Slot.hit at s
  refine ⟨h,?_⟩
  obtain ⟨p,b⟩ := h
  simp only [live,mem_filter,mem_univ,true_and] at p
  obtain ⟨_,stop,busy⟩ := p
  cases hot
  · obtain ⟨j,l,u,q⟩ := eligible k i y x early stop busy
    refine ⟨j,l,u,?_,q⟩
    change j+9≤v.t
    rcases good with z|⟨w,same,c,f⟩
    · omega
    rw [←s] at f
    rw [←same j u] at q
    by_contra! n
    exact noPair (departed q (u.trans lo) n) le_rfl c f
  obtain ⟨j,l,u,q⟩ := sharedNarrow k y x (b.mpr rfl) stop
  refine ⟨j,l,u,?_,q⟩
  change j+10≤v.t
  rcases good with z|⟨w,same,c,f⟩
  · omega
  rw [←s] at f
  rw [←same j u] at q
  by_contra! n
  exact noPair (stillNarrow q (u.trans lo) n) le_rfl c f

theorem retained (early : i<8) (x : Ticket) (b : Bits (span hot))
    (h : fresh k i y key v hot x) :
    fresh k i y key v hot (Wide.replace x (v.t-span hot) b) := by
  obtain ⟨⟨p,r⟩,j,l,u,d,q⟩ := h
  have le : j≤v.t-span hot := by omega
  have z : leave ((Event.path k x).site j) ((Event.path k y).site j) := by
    cases hot
    · exact q
    exact apart2 q
  obtain ⟨eq,e,g,w⟩ := preserve k i y x b early l u le z
  refine ⟨⟨?_,w.trans r⟩,j,l,u,d,?_⟩
  · simp only [live,mem_filter,mem_univ,true_and] at p ⊢
    exact ⟨eq.trans p.1,e,fun m => p.2.2 (g.mp m)⟩
  rw [Wide.start _ _ _ _ le (by omega)]
  exact q

theorem laneCount (early : i<8) (lo : 8≤v.t) (hi : v.t≤44) (good : target k y v) :
    (univ.filter fun x => lane k i y key hot x ∧ v.hit k x).card*2048 ≤
      (univ.filter (lane k i y key hot)).card*rate hot := by
  let H := fresh k i y key v hot
  let S := univ.filter fun x => lane k i y key hot x ∧ v.hit k x
  by_cases d : span hot≤v.t
  · have u := Wide.pointCount k (a:=v.t-span hot) (n:=span hot) (by omega)
      (by cases hot <;> decide) v.u H (retained k i y key v hot early)
    rw [Nat.sub_add_cancel d] at u
    have incl : S ⊆ univ.filter (fun x => H x ∧ (Event.path k x).site v.t=v.u) := by
      intro x m
      simp only [S,mem_filter,mem_univ,true_and] at m ⊢
      exact ⟨hitFresh k i y key v hot early lo good x m.1 m.2,m.2⟩
    have out : univ.filter H ⊆ univ.filter (lane k i y key hot) := by
      intro x m
      simp only [H,mem_filter,mem_univ,true_and,fresh] at m ⊢
      exact m.1
    have z := (Nat.mul_le_mul_right _ (card_le_card incl)).trans (u.trans (card_le_card out))
    rw [show 2048=2^span hot*rate hot by cases hot <;> decide,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ z
  have z : S=∅ := eq_empty_iff_forall_notMem.mpr fun x m => by
    simp only [S,mem_filter,mem_univ,true_and] at m
    have r := hitFresh k i y key v hot early lo good x m.1 m.2
    unfold fresh at r
    obtain ⟨_,j,_,_,q,_⟩ := r
    omega
  change S.card*2048 ≤ _
  simp [z]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
