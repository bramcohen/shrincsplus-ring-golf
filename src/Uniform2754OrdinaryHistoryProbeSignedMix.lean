import Uniform2754OrdinaryHistoryProbeSignedSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

def entire (w : Path) := univ.filter fun z : Point => frontier w z.1.val z.2

theorem entireFront (w : Path) : ∀ s ∈ entire w,frontier w s.1.val s.2 :=
  fun _ hs => (mem_filter.mp hs).2

theorem entireBound (w : Path) : (entire w).card ≤ 1033 := by
  have h : (∑ d : Fin 10,(2^d.val+1)) = (1033:ℕ) := by decide +kernel
  let f := fun d : Fin 10 => (sites w d).image fun y => (d,y)
  have s : entire w ⊆ univ.biUnion f := by
    rintro ⟨d,y⟩ hy
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hy).2⟩)⟩
  rw [←h]
  exact (card_le_card s).trans (card_biUnion_le.trans
    (sum_le_sum fun d _ => card_image_le.trans (sitesCard w d)))

variable {a w : Path} {c : PhysicalRanks.Column} {q : Probe}
theorem Seen.same {u v : Point} (e : Seen w a u) (f : Seen w a v) : u=v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change frontier w i.val x ∧ a.site (36+i.val)=x at e
  change frontier w j.val y ∧ a.site (36+j.val)=y at f
  obtain ⟨e,rfl⟩ := e
  obtain ⟨f,rfl⟩ := f
  have h : i=j := Fin.ext (unique e f (by omega) (by omega))
  subst j;rfl

theorem reportSeen (start : (completePath a c).site 36 ≠ w.site 36)
    (ok : Possible w (completePath a c) q) :
    ∃ r : Atom (entire w),report (entire w) a c = some r ∧
      (r.1.val ∈ common w ∨ r.1.val ∈ extra w q) := by
  obtain ⟨z,h,e⟩ : ∃ z, (z ∈ common w ∨ z ∈ extra w q) ∧ Seen w (completePath a c) z := by
    rcases triggered start ok with ⟨z,h,g⟩|⟨z,h,g⟩
    · exact ⟨z,Or.inl h,g⟩
    exact ⟨z,Or.inr h,g⟩
  have sel : ∃ r : entire w,selectedSite a c r.val := by
    refine ⟨⟨z,mem_filter.mpr ⟨mem_univ _,e.1⟩⟩,?_⟩
    exact (extSite a c (t:=36+z.1.val) (by omega)).symm.trans e.2
  have f : Seen w (completePath a c) sel.choose.val :=
    ⟨entireFront w _ sel.choose.property,(extSite a c (by omega)).trans sel.choose_spec⟩
  rw [report,dif_pos sel]
  refine ⟨_,rfl,?_⟩
  simpa only [f.same e] using h
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def pick (R S : Finset Point) := univ.filter fun x : R => x.val ∈ S
theorem pickBound (R S : Finset Point) : (pick R S).card ≤ S.card := by
  have sub : (pick R S).image Subtype.val ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have h := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at h
  exact h

def Fits (w : Path) (hit : Report (entire w) → Finset Probe) :=
  ∀ x,∀ q ∈ hit x,∃ a c, (completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x ∧ Possible w (completePath a c) q

variable {w : Path} {hit : Report (entire w) → Finset Probe}
def scope (e : Fits w hit) : Reach (entire w) hit where
  common := pick (entire w) (common w)
  extra := fun q => pick (entire w) (extra w q)
  fixed := (pickBound _ _).trans (commonBound w)
  localBound q := (pickBound _ _).trans (extraBound w q)
  dark := by
    apply eq_empty_of_forall_notMem
    intro q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r,g,_⟩ := reportSeen start v
    rw [g] at p
    contradiction
  support := by
    intro r q h
    obtain ⟨a,c,start,p,v⟩ := e _ q h
    obtain ⟨r',g,t⟩ := reportSeen start v
    have := Option.some.inj (g.symm.trans p)
    subst r'
    rcases t with t|t
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,t⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,t⟩)

theorem signedOK (e : Fits w hit) {n : ℕ} {b M : ℚ} (low : 0 ≤ b)
    (reserve : (32+6*n)*b ≤ M) :
    Signed.Good hit none n (table (entire w) 1033 M b) :=
  (scope e).good (by norm_num) (by exact_mod_cast entireBound w) low reserve

end Seam
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq X]
variable (j0 : J) (v : J → ℚ)

def conditional (x : X) (j : J) := if x=d then (if j=j0 then 1 else 0) else v j
def tag (p : X → ℚ) (a : X × J) := p a.1 * conditional d j0 v a.1 a.2

theorem conditionalMass (tot : ∑ j,v j=1) (p : X → ℚ) (x : X) :
    ∑ j,tag d j0 v p (x,j) = p x := by
  by_cases h : x=d <;> simp [tag,conditional,h,←mul_sum,tot]
theorem tagSum (tot : ∑ j,v j=1) (p : X → ℚ) :
    ∑ a,tag d j0 v p a = ∑ x,p x := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => conditionalMass d j0 v tot p x

theorem conditionalLow (low : ∀ j,0 ≤ v j) (x : X) (j : J) :
    0 ≤ conditional d j0 v x j := by
  unfold conditional
  split_ifs <;> first | exact low j | norm_num

theorem Lift.tagged (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    {p q : X → ℚ} (e : Lift d p q) :
    Lift (d,j0) (tag d j0 v p) (tag d j0 v q) := by
  refine ⟨fun a => mul_nonneg (e.1 _) (conditionalLow d j0 v low _ _),?_,?_⟩
  · rw [tagSum d j0 v tot,tagSum d j0 v tot];exact e.2.1
  rintro ⟨x,j⟩ h
  by_cases u : x=d
  · subst x
    have t : j≠j0 := fun p => h (by rw [p])
    simp [tag,conditional,t]
  exact mul_le_mul_of_nonneg_right (e.2.2 x u) (conditionalLow d j0 v low x j)

theorem Good.tagged (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    {p : X → ℚ} {n : ℕ} (e : Good hit d n p) (dark : hit d=∅)
    {g : X × J → Finset B} (sub : ∀ x j,g (x,j) ⊆ hit x) :
    Good g (d,j0) n (tag d j0 v p) := by
  constructor
  · rintro ⟨x,j⟩ h
    by_cases u : x=d
    · subst x
      have t : j≠j0 := fun k => h (by rw [k])
      simp [tag,conditional,t]
    exact mul_nonneg (e.1 x u) (conditionalLow d j0 v low x j)
  intro S hs
  rw [Fintype.sum_prod_type]
  refine (e.2 S hs).trans (sum_le_sum ?_)
  intro x _
  split
  · rename_i h
    refine le_trans (conditionalMass d j0 v tot p x).ge (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    exact (if_pos (show ∀ q ∈ S,q ∉ g (x,j) from fun q hq hk => h q hq (sub x j hk))).symm
  rename_i h
  have u : x≠d := by intro b;subst x;simp [dark] at h
  apply sum_nonneg
  intro j _
  split
  · exact mul_nonneg (e.1 x u) (conditionalLow d j0 v low x j)
  exact le_rfl
end Signed
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Account {X : Type} (p : X → Path) (w : Path) where
  pool : Finset X
  A : Bool → ℚ
  M : ℚ
  law : Law p w pool A
  mass : A false ≤ M

variable {X J : Type} [Fintype J] [DecidableEq J] {p : X → Path} {w : Path}
  (j0 : J) (v : J → ℚ)
abbrev Leaf (w : Path) (J : Type) := Report (entire w) × J

def Account.source (a : Account p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (frequency (entire w) p a.pool)
def Account.price (a : Account p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (table (entire w) 1033 a.M (a.A true))

def reserved : List (Account p w) → Prop
  | [] => True
  | a::L => (32+6*((L.length+1:ℕ):ℚ))*a.A true ≤ a.M ∧ reserved L

variable {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
  (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
  (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)

include tot low
theorem Account.lift (a : Account p w) :
    Signed.Lift (none,j0) (a.source j0 v) (a.price j0 v) := by
  exact Signed.Lift.tagged none j0 v tot low
    (validLift a.law (by norm_num : (0:ℚ)<1033) (entireFront w) a.mass)

theorem lifts (L : List (Account p w)) :
    List.Forall₂ (Signed.Lift (none,j0)) (L.map (Account.source j0 v)) (L.map (Account.price j0 v)) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a L ih => exact List.Forall₂.cons (a.lift j0 v tot low) ih

include ok sub
theorem enough (L : List (Account p w)) (bound : reserved L) :
    Signed.Ready fire (none,j0) 1 (L.map (Account.price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    exact ⟨Signed.Good.tagged hit none j0 v tot low
      (signedOK ok (a.law.base.low true) bound.1) (scope ok).dark sub, ih bound.2⟩

theorem guardedPrice (L : List (Account p w)) (bound : reserved L)
    (special : Account p w) (S : Finset Probe) :
    Signed.eval fire ((special::L).map (Account.source j0 v)) S ≤
    Signed.eval fire ((special::L).map (Account.price j0 v)) S := by
  have dark : fire (none,j0) = ∅ :=
    subset_empty.mp ((sub none j0).trans (scope ok).dark.le)
  exact Signed.special fire (none,j0) dark (lifts j0 v tot low L)
    (enough j0 v tot low ok sub L bound) (special.lift j0 v tot low) S
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (w : Path)
structure Ranks (J : Type) where
  helper : J → ℕ → ℕ
  goal : ℕ → ℕ
  column : PhysicalRanks.Column → GuardWord
  last : GuardWord
variable (r : Ranks J)
def serves (a : Path) (c : PhysicalRanks.Column) (j : J) : Probe → Prop
  | .later t ys => 36 ≤ t ∧ t < 44 ∧ ys.length = 45-t ∧
      (Direct (unitTape a) w (fun _ => r.helper j) r.goal t ∨
        branchHit (unitTape a) () ys (t+1) (Sibling w t))
  | .last i => Masks.supplies (endAt a (r.column c)) (endAt w r.last) i
  | _ => False

theorem possible {a : Path} {c : PhysicalRanks.Column} {j : J} {q : Probe}
    (h : serves w r a c j q) : Possible w a q := by
  cases q with
  | early | cover => exact False.elim h
  | last i => exact ⟨_,_,h⟩
  | later t ys =>
    obtain ⟨u,v,f,h⟩ := h
    refine ⟨u,v,f,h.imp_left ?_⟩
    rintro (⟨_,e⟩|⟨_,e,_⟩)
    · change a.site (t+1) = Sibling w t at e
      rw [a.follows] at e
      exact e ▸ pairStep _ _
    change step (a.site t) (!(a.dir t))=Sibling w t at e
    exact e ▸ pairStep _ _

variable (S : Finset Probe)
def recorded (x : Leaf w J) : Finset Probe :=
  S.filter fun q => ∃ a c,(completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x.1 ∧ serves w r (completePath a c) c x.2 q

def allFires (x : Report (entire w)) : Finset Probe :=
  S.filter fun q => ∃ a c,(completePath a c).site 36 ≠ w.site 36 ∧
    report (entire w) a c=x ∧ Possible w (completePath a c) q

theorem recordsFit : Fits w (allFires w S) := fun _ _ h => (mem_filter.mp h).2

theorem recordsIn (x : Report (entire w)) (j : J) :
    recorded w r S (x,j) ⊆ allFires w S x := by
  intro q h
  obtain ⟨h,a,c,st,eq,ok⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨h,a,c,st,eq,possible w r ok⟩

theorem records {a : Path} {c : PhysicalRanks.Column} {j : J} {q : Probe}
    (st : (completePath a c).site 36 ≠ w.site 36) (need : q ∈ S)
    (h : serves w r (completePath a c) c j q) :
    q ∈ recorded w r S (report (entire w) a c,j) :=
  mem_filter.mpr ⟨need,_,_,st,rfl,h⟩

variable [Fintype J] [DecidableEq J] {X : Type} {p : X → Path}
theorem terminalCharge (j0 : J) (v : J → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (L : List (Account p w)) (bound : reserved L)
    (special : Account p w) (U : Finset Probe) :
    Signed.eval (recorded w r S) ((special::L).map (Account.source j0 v)) U ≤
    Signed.eval (recorded w r S) ((special::L).map (Account.price j0 v)) U :=
  guardedPrice j0 v tot low (recordsFit w S) (recordsIn w r S) L bound special U

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {w a b : Path} {c f : PhysicalRanks.Column} {r : Atom (entire w)}

theorem present (e : report (entire w) a c = some r) :
    Seen w (completePath a c) r.1.val := by
  have p := (active e).1
  exact ⟨entireFront w _ r.1.property,(extSite _ _ (by omega)).trans p⟩

theorem agreesDir (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {t : ℕ} (lo : 36+r.1.val.1.val ≤ t ∨ 44≤t) :
    (completePath a c).dir t = (completePath b f).dir t := by
  have col := (active e).2.1.trans (active g).2.1.symm
  by_cases h : t<44
  · let i : Fin (8-r.1.val.1.val) := ⟨t-(36+r.1.val.1.val),by omega⟩
    have eq := congrFun ((active e).2.2.trans (active g).2.2.symm) i
    simp only [tailBits,i,Nat.add_sub_of_le (show 36+r.1.val.1.val ≤ t by omega)] at eq
    simp only [completePath,if_pos h,eq]
  simp only [completePath,if_neg h,col]

theorem agreesSite (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {t : ℕ} (lo : 36+r.1.val.1.val ≤ t) :
    (completePath a c).site t = (completePath b f).site t := by
  induction lo with
  | refl => exact (present e).2.trans (present g).2.symm
  | step h ih => rw [Path.follows,Path.follows,ih,agreesDir e g (Or.inl h)]

theorem agreesEnd (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) (word : PhysicalRanks.Column → GuardWord) :
    endAt (completePath a c) (word c) = endAt (completePath b f) (word f) := by
  have t := agreesSite e g (t:=45) (by omega)
  rw [show 45=44+1 by rfl,(completePath a c).follows 44,(completePath b f).follows 44,agreesDir e g (Or.inr le_rfl)] at t
  have site := singleStep t
  have col := (active e).2.1.trans (active g).2.1.symm
  rw [endAt,endAt,site,agreesDir e g (Or.inr le_rfl),agreesDir e g (Or.inr (by decide : 44≤45)),col]
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {a w : Path} {n t : ℕ}

theorem frontBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) (al : AliasSite (a.site t) (w.site t)) :
    36+n=t := by
  have g : frontier w (t-36) (a.site (36+(t-36))) :=
    ⟨_,tapeReach w.site w.dir w.follows 36 (t-36),by rw [Nat.add_sub_of_le lo];exact al⟩
  have u := unique front g k (by omega)
  omega
theorem centerBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) (e : a.site t=w.site t) :
    36+n ≤ t := by
  have start := noCenter front k
  induction t with
  | zero => omega
  | succ t ih =>
    have l : 36≤t := by
      by_contra! h
      exact start (by rw [show 36=t+1 by omega];exact e)
    by_cases h : a.site t=w.site t
    · exact (ih l (by omega) h).trans (by omega)
    rw [a.follows,w.follows] at e
    have u := frontBefore front k l (by omega) (aliasNeeded h e)
    omega

theorem directBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) {u v : ℕ → ℕ}
    (e : Direct (unitTape a) w (fun _ => u) v t) : 36+n ≤ t := by
  by_cases h : a.site t=w.site t
  · exact centerBefore front k lo up h
  apply le_of_eq
  apply frontBefore front k lo up
  rcases e with ⟨_,f⟩|⟨_,f,_⟩
  · change a.site (t+1)=Sibling w t at f
    rw [a.follows] at f
    exact aliasNeeded h f
  exact aliasNeeded h f
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

theorem incomingPair (x : Site) (b : Bool) : Pair (incoming x b) (step x b) := by
  have e : step (incoming x b) (!b) = step x b := by
    apply Fin.ext
    cases b <;> simp [step,incoming] <;> omega
  exact e ▸ pairStep _ _

theorem childOf {a : Path} {t i : ℕ} {x : Site} (ys : List Bool)
    (lo : t ≤ i) (hi : i < t+ys.length) (e : a.site i=trace ys t x i) :
    branchHit (unitTape a) () ys t x := by
  induction ys generalizing t x with
  | nil => simp at hi;omega
  | cons b ys ih =>
    rw [List.length_cons] at hi
    rw [branchHit]
    by_cases k : t=i
    · subst i
      left
      change Pair (a.site t) _
      rw [e,trace,if_pos rfl]
      exact incomingPair x b
    rw [trace,if_neg k] at e
    right
    exact ih (by omega) (by omega) e

theorem serveHit {a w : Path} {n t : ℕ} {u v : ℕ → ℕ} {ys : List Bool}
    (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (hi : t<44) (len : ys.length=45-t)
    (m : branchHit (unitTape a) () ys (t+1) (Sibling w t)) :
    Direct (unitTape a) w (fun _ => u) v t ∨
      (t < 36+n ∧ a.site (36+n)=trace ys (t+1) (Sibling w t) (36+n)) := by
  by_cases h : a.site (t+1)=Sibling w t
  · exact Or.inl (Or.inl ⟨(),h⟩)
  have z := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at z
  obtain ⟨i,l,g,r,e⟩ := branchTrigger ys (by omega) (branchStep lo z) h m
  have v' : frontier w (i-36) (a.site (36+(i-36))) := by rw [show 36+(i-36)=i by omega];exact r
  have b := unique f v' k (by omega)
  right
  rw [show 36+n=i by omega]
  exact ⟨by omega,e⟩
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {w a b : Path} {c f : PhysicalRanks.Column} {r : Atom (entire w)}
    {u v : ℕ → ℕ} {t : ℕ}
theorem directTransfer (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) (lo : 36≤t) (up : t≤44)
    (h : Direct (unitTape (completePath a c)) w (fun _ => u) v t) :
    Direct (unitTape (completePath b f)) w (fun _ => u) v t := by
  have k := present e
  have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [k.2];exact k.1
  have late := directBefore fr (by omega) lo up h
  rcases h with ⟨_,p⟩ | ⟨_,p,q⟩
  · exact Or.inl ⟨(),(agreesSite e g (show 36+r.1.val.1.val ≤ t+1 by omega)).symm.trans p⟩
  right
  refine ⟨(),?_,q⟩
  change step ((completePath b f).site t) (!((completePath b f).dir t)) = Sibling w t
  rw [←agreesSite e g late,←agreesDir e g (Or.inl late)]
  exact p

variable {J : Type} {j : J} {ranks : Ranks J}
theorem serveTransfer (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {q : Probe}
    (h : serves w ranks (completePath a c) c j q) :
    serves w ranks (completePath b f) f j q := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    rw [serves] at h ⊢
    rw [←agreesEnd e g ranks.column]
    exact h
  | later t ys =>
    obtain ⟨l,u,n,p⟩ := h
    refine ⟨l,u,n,?_⟩
    have k := present e
    have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
      rw [k.2];exact k.1
    rcases p with p|p
    · exact Or.inl (directTransfer e g l u.le p)
    rcases serveHit (u:=ranks.helper j) (v:=ranks.goal) fr (by omega) l u n p with p|⟨lo,eq⟩
    · exact Or.inl (directTransfer e g l u.le p)
    right
    exact childOf ys lo (by omega) ((agreesSite e g le_rfl).symm.trans eq)

end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {w a : Path} {c : PhysicalRanks.Column} {r : Atom (entire w)}
    {J : Type} {j : J} {ranks : Ranks J}
theorem exactRecord {S : Finset Probe} {q : Probe}
    (start : (completePath a c).site 36 ≠ w.site 36) (need : q ∈ S) :
    q ∈ recorded w ranks S (report (entire w) a c,j) ↔
      serves w ranks (completePath a c) c j q := by
  refine ⟨?_,records w ranks S start need⟩
  intro h
  obtain ⟨_,b,f,t,g,k⟩ := mem_filter.mp h
  change report (entire w) b f = report (entire w) a c at g
  obtain ⟨r,d,_⟩ := reportSeen t (possible w ranks k)
  exact serveTransfer d (g.symm.trans d) k

theorem beforeOrAfter (e : report (entire w) a c = some r)
    {t : ℕ} {ys : List Bool} (lo : 36≤t) (hi : t<44) (len : ys.length=45-t) :
    serves w ranks (completePath a c) c j (.later t ys) ↔
    (36+r.1.val.1.val ≤ t ∧ Direct (unitTape (completePath a c)) w
      (fun _ => ranks.helper j) ranks.goal t) ∨
      (t < 36+r.1.val.1.val ∧ r.1.val.2 = trace ys (t+1) (Sibling w t) (36+r.1.val.1.val)) := by
  have k := present e
  have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [k.2];exact k.1
  constructor
  · rintro ⟨_,_,_,p|p⟩
    · exact Or.inl ⟨directBefore fr (by omega) lo hi.le p,p⟩
    rcases serveHit (u:=ranks.helper j) (v:=ranks.goal) fr (by omega) lo hi len p with p|⟨u,h⟩
    · exact Or.inl ⟨directBefore fr (by omega) lo hi.le p,p⟩
    exact Or.inr ⟨u,k.2.symm.trans h⟩
  rintro (⟨_,p⟩|⟨u,h⟩)
  · exact ⟨lo,hi,len,Or.inl p⟩
  exact ⟨lo,hi,len,Or.inr (childOf ys u (by omega) (k.2.trans h))⟩
end Seam
end

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

variable [DecidableEq X]

def adjust (v : X → ℚ) (a : ℚ × ℚ) (x : X) :=
  (if x=d then a.1 else 0) + a.2*v x

def mix : List (ℚ × ℚ) → (ℕ → ℚ) → ℕ → ℚ
  | [],f,i => f i
  | a::L,f,i => a.1 * mix L f i + a.2 * mix L f (i+1)

theorem distribute (dark : hit d=∅) (v : X → ℚ) (a : ℚ × ℚ)
    (L : List (X → ℚ)) (S : Finset B) :
    eval hit (adjust d v a :: L) S =
    a.1 * eval hit L S + a.2 * eval hit (v::L) S := by
  rw [eval,eval]
  simp only [adjust,add_mul,sum_add_distrib,ite_mul,zero_mul,mul_assoc,←mul_sum]
  simp [dark]

theorem mixEval (dark : hit d=∅) (v : X → ℚ) (L : List (ℚ × ℚ))
    (K : List (X → ℚ)) (S : Finset B) (i : ℕ) :
    eval hit (L.map (adjust d v) ++ List.replicate i v ++ K) S =
    mix L (fun j => eval hit (List.replicate j v ++ K) S) i := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.cons_append,List.cons_append,distribute hit d dark,
      mix,ih,←ih (i+1),List.replicate_succ,List.append_assoc,List.append_assoc,
      List.cons_append,perm hit (middle _ _ _)]

theorem collect (dark : hit d=∅) (v : X → ℚ) (L : List (ℚ × ℚ)) (S : Finset B) :
    eval hit (L.map (adjust d v)) S =
    mix L (fun j => eval hit (List.replicate j v) S) 0 := by
  simpa using mixEval hit d dark v L [] S 0

theorem mixLe (L : List (ℚ × ℚ)) (low : ∀ a ∈ L,0 ≤ a.1 ∧ 0 ≤ a.2)
    {f g : ℕ → ℚ} (i : ℕ) (bound : ∀ j,i ≤ j → j ≤ i+L.length → f j ≤ g j) :
    mix L f i ≤ mix L g i := by
  induction L generalizing i with
  | nil => exact bound i le_rfl le_rfl
  | cons a L ih =>
    have t := low a (by simp)
    have e : ∀ b ∈ L,0 ≤ b.1 ∧ 0 ≤ b.2 := fun b hb => low b (by simp [hb])
    rw [List.length_cons] at bound
    rw [mix,mix]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih e i (fun j h k => bound j h (by omega))) t.1)
      (mul_le_mul_of_nonneg_left
      (ih e (i+1) (fun j h k => bound j (by omega) (by omega))) t.2)

end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
