import Uniform2754ChainThreePins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

theorem frameOrigin (k : Fin 3) (u : Fin 64) (d : ℕ) (t : Directions) :
    (Partial.frame (goal 0 t) d).site =
      AnyCut.normal (root k u) 0 (d+1) (frameAt k u d t).site := by
  have z : Coins.backward t 0 (siteAt 0) = siteAt 0 := Coins.right t 0 (siteAt 0)
  have g : (goal 0 t).site d =
      AnyCut.normal (root k u) 0 d ((Coins.through t (root k u)).site d) := by
    have e : AnyCut.normal (root k u) 0 0 (root k u) = siteAt 0 := by
      simp [AnyCut.normal,Geometry.size]
    have h := motionNormal (root k u) (AnyCut.normal (root k u) 0 0 (root k u),t) d
    rw [rawOffset,e] at h
    rw [goal,z]
    exact h.symm
  simp only [Partial.frame,frameAt,Sibling,g,normalStep _ (Nat.zero_le d)]
  rfl

theorem normalizedMark (k : Fin 3) (u : Fin 64) (hd : d < 44) (a : ℕ) (v : ℤ) (t : Directions) :
    (markLocation k u hd a v).pos t = Partial.target (Partial.frame (goal 0 t) d) a v := by
  let f := frameAt k u d t
  have eq := Coins.affine (root k u) (Nat.zero_le (d+1)) (Nat.le_add_right _ a)
    (Partial.target f a v) f.site
  rw [Nat.add_sub_cancel_left] at eq
  have pt := Flex.atTarget f a v
  apply Partial.locate
  change (Partial.frame (goal 0 t) d).atSite a
    (AnyCut.normal (root k u) 0 (d+1+a) (Partial.target f a v)) _
  have rev : (Partial.frame (goal 0 t) d).reverse = f.reverse := rfl
  unfold FrameOf.atSite at pt ⊢
  rw [rev,frameOrigin k u]
  change Geometry.same (Geometry.orient f.reverse
    (AnyCut.normal (root k u) 0 (d+1) f.site).val _ _) _
  simp only [Geometry.orient,Geometry.same] at pt eq ⊢
  split_ifs at pt ⊢ <;> omega

#print axioms normalizedMark

variable {w : Contacts.Path} {V : Finset Seed} {M : ℚ}

theorem uniqueGrade {i j r m n : ℕ} {x : Seed} (jl : j ≤ 8) (rl : r ≤ 8)
    (h : inGroup (play x) w i 8 j n) (a : inGroup (play x) w i 8 r m) : j = r := by
  obtain ⟨v,l,u,h⟩ := h.hit
  obtain ⟨z,g,b,a⟩ := a.hit
  have t := size_pos j
  have q := size_pos r
  have h₁ : (Partial.frame w i).marker (unitTape (play x)) (i+1) j v () := ⟨l,by omega,h⟩
  have h₂ : (Partial.frame w i).marker (unitTape (play x)) (i+1) r z () := ⟨g,by omega,a⟩
  exact (FrameOf.oneMark h₁ h₂ (by omega) (by omega)).1

theorem saved {d : ℕ} {l : Fin 4} {j a n : ℕ} (jl : j ≤ 7)
    (early : d+l.val < 36) (sm : a ≤ 8) (seen : ∀ x ∈ V, Flex.Wide.Repair.Hybrid.kept d l j (play x) w)
    (grade : ∀ x ∈ V, inGroup (play x) w (d+l.val) 8 a n)
    (sp : Sparse play blank V (d+l.val+1+a) M) :
    Stored play w V (d+l.val) j M := by
  have low := sparseNonneg play sp
  refine store jl seen ?_
  intro U r m _ hi sub h
  refine ⟨early,hi,low,fun x hx => (h x hx).hit,?_⟩
  intro T st same
  rcases T.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · intro A p _
    have z : A = ∅ := eq_empty_of_forall_notMem fun y hy => notMem_empty _ (e ▸ p hy)
    rw [z,card_empty,Nat.cast_zero,zero_mul]
    exact low
  have e := uniqueGrade sm hi (grade x (sub (st hx))) (h x (st hx))
  subst r
  exact sparseMono play sp (st.trans sub) le_rfl

#print axioms saved

def archived {b m : ℕ} (hj : d < 36) (step : d < b) (small : a ≤ 8)
    (low : m ≤ 7) (eligible : a=m ∨ 0 < m ∧ a=m+1)
    (k : Fin 3) (u : Fin 64) (v : ℤ) (option : v ∈ options 8 a (Flex.Wide.Repair.width m))
    (J : Journey (d+1+a)) (landing : J.atEnd = markLocation k u (by omega : d<44) a v) :
    Guide b where
  support := J.support
  hot := false
  account _ := .marked ⟨d,0,m,low,by simpa using hj⟩ J.mass
  rate _ := 0
  stable := J.stable
  invariant := J.invariant
  ready := by
    intro t U sub
    have grade (x) (h : x ∈ U) :
        inGroup (play x) (goal 0 t) d 8 a (Flex.Wide.Repair.width m) := by
      refine ⟨v,option,?_⟩
      rw [J.land t x (sub h),landing,normalizedMark]
    have seen (x) (h : x ∈ U) : Flex.Wide.Repair.Hybrid.kept d 0 m (play x) (goal 0 t) := by
      rcases eligible with e|⟨l,e⟩
      · exact Or.inl (e ▸ grade x h)
      exact Or.inr ⟨l,e ▸ grade x h⟩
    exact ⟨step,saved low (l:=0) (d:=d) (by simpa using hj) small seen grade
      (sparseMono play (J.sparse t) sub le_rfl)⟩
  state _ := rfl
  nonnegative _ := le_rfl
  bound := by intro t h;cases h

#print axioms archived

def farGuide (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (u : Fin 64) :=
  let a := Ordinary2754.Triple.far s
  have l : a ≤ 1 := by unfold a Ordinary2754.Triple.far;split <;> omega
  have option : (0:ℤ) ∈ options 8 a (Flex.Wide.Repair.width a) := by
    interval_cases a <;> decide +kernel
  archived (by omega : j.val < 36) (alignedBounds hj).1 (by omega : a ≤ 8)
    (by omega : a ≤ 7) (.inl rfl) k u 0 option
    (rootHit (farTime hj s) k u (markLocation k u j.isLt a 0)) rfl

def middleGuide (j : Fin 44) (hj : j.val ≤ 27) (k : Fin 3) (u : Fin 64) :=
  archived (by omega : j.val < 36) (alignedBounds hj).1 (by decide : 1 ≤ 8)
    (by decide : 1 ≤ 7) (.inl rfl) k u 1 (by decide +kernel)
    (rootHit (by omega : j.val+1+1 ≤ 44) k u (markLocation k u j.isLt 1 1)) rfl

theorem Holds.farStored {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    physicalSeeds k b r (g 0).succ ∈ (farGuide j s hj k r.1.1).support (turnTape r) :=
  h.left

theorem Holds.middleStored {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    physicalSeeds k b r (g 1).succ ∈ (middleGuide j hj k r.1.1).support (turnTape r) :=
  h.middle

#print axioms Holds.farStored
#print axioms Holds.middleStored

theorem coldMarker {i : Fin (n+1)} {r : Ticket} {k : Fin 3} {z : ℤ}
    {b : Bucket (n+1)} (h : Partial.markAt (Event.path k (b i)) (Event.path k r) j.val a z)
    (ha : a ≤ 9) (small : z < size a) :
    false = decide ((Event.path k (b i)).site (alignedStart j) =
      (Event.path k r).site (alignedStart j)) := by
  symm
  apply decide_eq_false
  intro e
  have m := (Partial.returnCenter h ha (h:=remaining j) (by unfold remaining;omega) e).2
  omega

theorem Holds.farCold {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    (farGuide j s hj k r.1.1).hot =
      decide ((Event.path k (b (g 0).succ)).site (alignedStart j) =
        (Event.path k r).site (alignedStart j)) :=
  coldMarker (a:=Ordinary2754.Triple.far s) (z:=0) h.2.2.1.2.1
    (by unfold Ordinary2754.Triple.far;split <;> omega) (size_pos _)

theorem Holds.middleCold {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {p : Atom n} (h : Holds j s hj g k r b p) :
    (middleGuide j hj k r.1.1).hot =
      decide ((Event.path k (b (g 1).succ)).site (alignedStart j) =
        (Event.path k r).site (alignedStart j)) :=
  coldMarker (a:=1) (z:=1) h.2.2.1.2.2.1 (by decide) (by decide)

#print axioms Holds.farCold
#print axioms Holds.middleCold



def amountAt (i x : ℕ) := Wave.amount 512 10 i x - 2^(9-8)

theorem extraBand {i x : ℕ} (hi : i ≤ 7) (hx : x ≤ 2^i/2) :
    let m := Flex.Wide.Repair.band i (amountAt i x)
    m ≤ 7 ∧ (i=m ∨ 0 < m ∧ i=m+1) ∧
      (x:ℤ) ∈ options 8 i (Flex.Wide.Repair.width m) := by
  have e : (x:ℤ) ∈ options 8 i (amountAt i x) := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,?_⟩,rfl⟩
    unfold Geometry.size
    exact_mod_cast hx
  have c := Flex.Wide.Repair.classify (by omega : i ≤ 8) ⟨_,e⟩
  unfold Flex.Wide.Repair.canonical at c
  dsimp only [Flex.Wide.Repair.band]
  split
  next h => exact ⟨hi,.inl rfl,h ▸ e⟩
  next h =>
    obtain ⟨l,v⟩ := c.resolve_left h
    exact ⟨by omega,.inr ⟨by omega,by omega⟩,v ▸ e⟩

def extraGuide (k : Fin 3) (u : Fin 64) (j : Fin 44) (hj : j.val ≤ 27)
    (e : Fin 4) (he : 0 < e.val) (hu : e.val ≤ remaining j)
    (i : Fin (8-e.val+1)) (x : Fin (2^i.val/2+1)) : Guide (alignedStart j) :=
  let p := extraBand (by omega : i.val ≤ 7) (by omega : x.val ≤ 2^i.val/2)
  archived (by omega : j.val+e.val < 36) (by unfold alignedStart;omega)
    (by omega : i.val ≤ 8) p.1 p.2.1 k u x.val p.2.2
    (rootHit (by omega : j.val+e.val+1+i.val ≤ 44) k u
      (markLocation k u (by omega : j.val+e.val < 44) i.val x.val)) rfl

theorem Holds.extraStored {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n}
    {r : Ticket} {b : Bucket (n+1)} {e : Fin 4} {l : Fin n}
    {i : Fin (8-e.val+1)} {x : Fin (2^i.val/2+1)}
    (h : Holds j s hj g k r b ⟨e,some (l,⟨i,x⟩)⟩) (he : 0 < e.val) :
    let L := extraGuide k r.1.1 j hj e he h.2.2.2.1.1 i x
    physicalSeeds k b r l.succ ∈ L.support (turnTape r) ∧
      L.hot = decide ((Event.path k (b l.succ)).site (alignedStart j) =
        (Event.path k r).site (alignedStart j)) :=
  ⟨h.extra,(decide_eq_false h.2.2.2.2.2.1).symm⟩

#print axioms Holds.extraStored

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
