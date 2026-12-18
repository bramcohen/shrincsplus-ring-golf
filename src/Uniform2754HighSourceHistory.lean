import Uniform2754HighSourceProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

variable {k : Fin 3} {n i h : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}

theorem replayShape {a b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (e : realization k x i h a xs) (g : shape k (Event.path k x) i xs b) :
    realization k x i h b xs := by
  let D := Cover.profile (firstFrame k x i) (Event.tapes k a) (i+1) h
  let F := Cover.profile (firstFrame k x i) (Event.tapes k b) (i+1) h
  suffices u : ∀ {l r : ℤ} {ys : List (Cover.Mark (Fin n))},
      D.Trail 0 (size h) l r ys → shape k (Event.path k x) i ys b →
      F.Trail 0 (size h) l r ys by exact u e g
  intro l r ys t w
  induction t with
  | done => exact .done
  | @take l r m tail hit grow rest ih =>
    have u := hit.1
    have v : F.allowed m :=
      ⟨u.1,u.2.1,u.2.2.1,w m List.mem_cons_self⟩
    exact .take ⟨v,hit.2⟩ grow (ih fun z hz => w z (List.mem_cons_of_mem _ hz))

structure Incoming (k : Fin 3) (n i : ℕ) (x : Ticket) (H : Fin n → Ticket → Prop) where
  U : Finset (Fin n)
  C : Finset (Fin n)
  r : Fin n → ℕ
  d : Fin n → ℤ
  inner : Fin n
  separate : Disjoint C U
  exposed : ∀ a, Exposed k (i+1) (H a)
  untouched : ∀ a ∈ U, H a = (fun y => Event.owner k y≠Event.owner k x)
  center : ∀ a ∈ C, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1)
  stay : ∀ a ∈ C, ∀ t, i+1≤t → t≤44 → stableUntil k (i+1) t (H a)
  valid : ∀ a ∉ U ∪ C, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4
  site : ∀ a ∉ U ∪ C, ∀ y, H a y →
    (releaseFrame (Event.path k x) i (r a)).atSite 0 ((Event.path k y).site (r a)) (d a)
  unique : ∀ a ∉ U ∪ C, r a=i+1 → d a=1 → a=inner
  stable : ∀ a ∉ U ∪ C, ∀ t, i+1≤t → t≤44 → stableUntil k (r a) t (H a)

def Incoming.rate (v : Incoming k n i x H) := baseRate i v.U v.C v.r v.d

theorem Incoming.pos (v : Incoming k n i x H) (a : Fin n) : 0 ≤ v.rate a := by
  unfold rate baseRate
  split_ifs <;> positivity

theorem Incoming.describe (v : Incoming k n i x H) (hh : h≤11) (last : i+h≤44)
    {xs : List (Cover.Mark (Fin n))} {b : Bucket n}
    (e : realization k x i h b xs) (incoming : history H b) :
    ∃ w : Description k n i xs.length x H v.rate (owners xs)
        (fun a => history H a ∧ shape k (Event.path k x) i xs a),
      ∀ a ∈ owners xs, w.z a=heads xs a := by
  let T := owners xs
  let R := T \ (v.U ∪ v.C)
  let U := T ∩ v.U
  let C := T ∩ v.C
  have split : owners xs=R ∪ U ∪ C := by
    ext a
    simp only [T,R,U,C,mem_union,mem_sdiff,mem_inter]
    tauto
  have mem (a : Fin n) (ha : a∈R ∪ U ∪ C) : a∈owners xs := split.symm ▸ ha
  have bounds (a : Fin n) (ha : a∈owners xs) : i+1+(heads xs a).i≤44 := by
    have q : (heads xs a).i<h := (Cover.Band.Trail.after _ e _ (headSpec a ha).1).1.1
    omega
  have left : Disjoint U R := by
    rw [disjoint_left]
    exact fun a ha hr => (mem_sdiff.mp hr).2 (mem_union_left _ (mem_inter.mp ha).2)
  have right : Disjoint C (R ∪ U) := by
    rw [disjoint_left]
    intro a ha m
    rcases mem_union.mp m with hr|hu
    · exact (mem_sdiff.mp hr).2 (mem_union_right _ (mem_inter.mp ha).2)
    exact disjoint_left.mp v.separate (mem_inter.mp ha).2 (mem_inter.mp hu).2
  have paid (a : Fin n) (ha : a∈owners xs) : baseRate i U C v.r v.d a ≤ v.rate a := by
    simp [baseRate,rate,U,C,T,ha]
  have covered (a : Bucket n) (q : history H a ∧ shape k (Event.path k x) i xs a) :
      history H a ∧ ∀ z ∈ owners xs, matchesAt k (Event.path k x) i (heads xs z) (a z) :=
    ⟨q.1,((shapeIff (w:=Event.path k x) (i:=i) k a e hh).mp q.2).1⟩
  refine ⟨⟨R,U,C,heads xs,v.r,v.d,v.inner,h,Event.tapes k b,xs,rfl,e,hh,split,left,right,
    fun a ha => ⟨(headSpec a (mem a ha)).1,(headSpec a (mem a ha)).2.1⟩,
    fun a ha => bounds a (mem a ha),
    fun a ha => v.valid a (mem_sdiff.mp ha).2,
    fun a ha => v.site a (mem_sdiff.mp ha).2 (b a) (incoming a),
    fun a ha => v.unique a (mem_sdiff.mp ha).2,
    fun a ha => v.stable a (mem_sdiff.mp ha).2 _ (by omega) (bounds a (mem_sdiff.mp ha).1),
    fun a ha => v.untouched a (mem_inter.mp ha).2,
    fun a ha => v.center a (mem_inter.mp ha).2,
    fun a ha => v.stay a (mem_inter.mp ha).2 _ (by omega) (bounds a (mem_inter.mp ha).1),
    covered,paid⟩,fun _ _ => rfl⟩
#print axioms Incoming.describe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
