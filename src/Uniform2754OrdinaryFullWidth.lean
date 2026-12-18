import Uniform2754OrdinaryTwoFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000
section
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t j lag : ℕ} {f : FrameOf}
def base (f : FrameOf) (j : ℕ) :=
  ((size j*f.site.val+(if f.reverse then -1024 else 1024))%2049).toNat
theorem fullOffset {x : ℤ} {y : Site} (e : f.atSite j y (1024+x)) (l : 0 ≤ x) (h : x < size j) :
    ∃ k : Fin (2^j), y.val = (base f j+k.val)%2049 := by
  let z := if f.reverse then size j-1-x else x
  have a : size j=((2^j:ℕ):ℤ) := by simp [Geometry.size]
  have b := size_pos j
  have u : 0 ≤ z ∧ z < size j := by unfold z;split <;> omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change y.val = (base f j+z.toNat)%2049
  have := y.isLt
  cases c : f.reverse <;>
    simp only [z,base,FrameOf.atSite,Geometry.same,orient,c,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega
theorem fullPrice {y : Site} (ht : d ≤ t) (he : t ≤ 44)
    (hit : ∀ v ∈ S, ∃ x, 0 ≤ x ∧ x < size j ∧ f.atSite j ((p v).site d) (1024+x))
    (one : ∀ U ⊆ S, (∀ v ∈ U, ∀ w ∈ U, (p v).site d=(p w).site d) → Sparse p blank U d M)
    (sub : T ⊆ S) (dest : ∀ v ∈ T, (p v).site t=y)
    (delay : lag ≤ j+(t-d)) (short : lag ≤ 11) :
    Sparse p blank T t (M*(2^j/(2:ℚ)^lag)) := by
  have k (v : X) (hv : v ∈ S) : ∃ r : Fin (2^j), ((p v).site d).val=(base f j+r.val)%2049 := by
    obtain ⟨x,l,h,e⟩ := hit v hv
    exact fullOffset e l h
  letI : Nonempty (Fin (2^j)) := ⟨⟨0,by positivity⟩⟩
  choose! r hr using k
  have old : Sparse p r S d M := by
    apply perSite
    intro U u e
    apply one U u
    intro v hv w hw
    exact Fin.ext (by rw [hr v (u hv),hr w (u hw),e v hv w hw])
  exact clusterPrice old sub ht he (base f j) (fun v hv => hr v (sub hv)) dest le_rfl delay short
end
section
structure InteriorClub {X : Type} (p : X → Path) (w : Path) (S : Finset X) (i j : ℕ) (M : ℚ) : Prop where
  first : i < 36
  width : j ≤ 8
  low : 0 ≤ M
  hit : ∀ v ∈ S, ∃ x, 0 ≤ x ∧ x < size j ∧
    (frame w i).atSite j ((p v).site (i+1+j)) (1024+x)
  one : ∀ U ⊆ S, (∀ v ∈ U, ∀ a ∈ U, (p v).site (i+1+j)=(p a).site (i+1+j)) →
    Sparse p blank U (i+1+j) M
variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {i j t : ℕ} {M : ℚ}
variable (h : InteriorClub p w S i j M)
include h
theorem InteriorClub.lowFee : 0 ≤ reused i j M := mul_nonneg h.low (by positivity)
theorem InteriorClub.mark {v : X} (hv : v ∈ S) : ∃ x,markAt (p v) w i j x ∧ x < size j := by
  obtain ⟨x,l,b,e⟩ := h.hit v hv
  have := size_pos j
  exact ⟨x,⟨l,by omega,e⟩,by omega⟩
theorem InteriorClub.returnSite {y : Site} (sub : T ⊆ S) (endAt : ∀ a ∈ T,(p a).site t=y)
    (early : t≤44) (late : i+1+lag i ≤ t) : Sparse p blank T t (reused i j M) := by
  have := h.first
  have := h.width
  unfold lag at late
  exact fullPrice (j:=j) (lag:=lag i) (by omega) early h.hit h.one sub endAt
    (by unfold lag;omega) (by unfold lag;omega)
theorem InteriorClub.run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((pool p w S r).card:ℚ) ≤ bits8 r * reused i j M := by
  rcases (pool p w S r).eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (by unfold bits8;positivity) h.lowFee
  obtain ⟨mem,models⟩ := mem_filter.mp ha
  obtain ⟨_,m,sm⟩ := h.mark mem
  have late := afterRun h.first h.width m sm models e
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  have k1 := h.returnSite (T:=pool p w S r) (filter_subset _ _)
    (fun _ hx => prescribedSite8 (w:=w) (mem_filter.mp hx).2 e) (by omega) late
  rw [bits8,mul_comm,←mul_div_assoc,mul_one]
  exact longPrice v d k1 (Subset.refl _) (w:=w) (fun _ hx => (mem_filter.mp hx).2)
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {i j : ℕ} {M A : ℚ} {U : Finset X} (h : InteriorClub p w U i j M)
include h
theorem InteriorClub.stamped {e : Pin} (hs : stamp w e) (c : Column) :
    ((U.filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ reused i j M := by
  let T := U.filter fun x => extendedSite (p x) c e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact h.lowFee
  obtain ⟨mem,hit⟩ := mem_filter.mp hv
  obtain ⟨_,m,sm⟩ := h.mark mem
  have late := afterStamp h.first h.width m sm hs (c:=c) hit
  apply sparseCount (d:=min e.1 44) (p:=p)
  refine h.returnSite (y:=(p v).site (min e.1 44)) (filter_subset _ _) ?_ (min_le_right _ _) late
  intro x hx
  have k := (mem_filter.mp hx).2.trans hit.symm
  by_cases q : e.1 ≤ 44
  · simpa only [extendedSite,if_pos q,min_eq_left q] using k
  rw [min_eq_right (by omega : 44 ≤ e.1)]
  simp only [extendedSite,if_neg q] at k
  exact singleStep k
theorem InteriorClub.entry (l : 26 ≤ i) (total : (U.card:ℚ) ≤ A) :
    Input p w U .pending (fun b => if b then reused i j M else A) := by
  have a := h.first
  have b := h.width
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans total
    exact h.lowFee
  · intro v hv
    obtain ⟨_,m,sm⟩ := h.mark hv
    refine iff_of_false (fun he => ?_) (by decide)
    rw [show 36=i+1+(36-(i+1)) by omega] at he
    exact sm.ne (returnCenter m (by omega) (by omega) he).2
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using h.run v e
    cases r with
    | dark =>
      have l : ((pool p w U .dark).card:ℚ) ≤ A :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans total
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using l
    | initial n => cases n <;> simp [Run.atSlot,Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (h.returnSite (t:=44) (y:=y) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2) le_rfl (by unfold lag;omega))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => h.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {i j : ℕ} {M : ℚ} {U : Finset X} {D : Finset ℤ}
theorem InteriorClub.total (h : InteriorClub p w U i j M)
    (cover : ∀ a ∈ U, ∃ x ∈ D,(p a).site (i+1+j)=target (frame w i) j x) :
    (U.card:ℚ) ≤ D.card * M := by
  letI : DecidableEq X := Classical.decEq _
  let V := fun x => U.filter fun a => (p a).site (i+1+j)=target (frame w i) j x
  have sub : U ⊆ D.biUnion V := by
    intro a ha
    obtain ⟨x,hx,k⟩ := cover a ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,k⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le (s:=D) (t:=V))
  refine (Nat.cast_le.mpr z).trans ?_
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  exact sparseCount (h.one (V x) (filter_subset _ _) (fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
theorem InteriorClub.ticket (h : InteriorClub p w U i j M) (l : 26 ≤ i)
    (cover : ∀ a ∈ U, ∃ x ∈ D,(p a).site (i+1+j)=target (frame w i) j x) :
    Input p w U .pending (fun b => if b then reused i j M else D.card*M) :=
  h.entry l (h.total cover)
end

def offsets (w j n : ℕ) := (Ico (0:ℤ) (size j)).filter fun x =>
    Wave.amount w 10 j x - 2 = n
def lands (a w : Path) (i W j n : ℕ) :=
    ∃ x ∈ offsets W j n,a.site (i+1+j)=target (frame w i) j x
theorem lands.hit {a w : Path} {i W j n : ℕ} (h : lands a w i W j n) :
    ∃ x, 0 ≤ x ∧ x < size j ∧ (frame w i).atSite j (a.site (i+1+j)) (1024+x) := by
  obtain ⟨x,v,r⟩ := h
  obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp v).1
  exact ⟨x,l,u,r.symm ▸ atTarget _ _ _⟩
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u b i j J n : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
theorem windowInteriorClub (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (lo : 4*b ≤ i) (hi : i < 36) (small : j ≤ 8)
    (sub : V ⊆ U) (group : ∀ a ∈ V,lands (p a) w i J j n)
    (low : 0 ≤ N) (price : M*startCost u b i j v ≤ N) :
    InteriorClub p w V i j N := by
  refine ⟨hi,small,low,fun a ha => (group a ha).hit,?_⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact low
  have link : ready b (i+1+j) v ∧ startCost u b i j v=startPin u b (i+1+j) v := by
    cases v with
    | pending => exact ⟨trivial,rfl⟩
    | centered => exact ⟨by change 4*b ≤ i+1+j;omega,rfl⟩
    | released y d r m =>
      obtain ⟨_,hy,hd,ok,k,_⟩ := old.2
      obtain ⟨x,l,t,e⟩ := (group a (st ha)).hit
      have h := size_pos j
      have w1 := minAgeBound (i:=i) (j:=j) (x:=x) (rev:= !w.dir i) (by omega)
        (k a (sub (st ha))) ok ⟨l,by omega,e⟩
      exact ⟨by change 4*y+d+1 ≤ i+1+j;omega,if_neg (by omega)⟩
  rw [link.2] at price
  exact sparseMono p (initialPin hw old (st.trans sub) link.1 (by omega)
    (y:=(p a).site (i+1+j)) (fun x hx => eq x hx a ha)) (Subset.refl _) price
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u i j k r J n : ℕ} {key : X → Fin u} {U V : Finset X} {M : ℚ}
theorem InteriorClub.cross (h : InteriorClub p w U i j M) (order : i < k) (hi : k < 36)
    (small : r ≤ 8) (sub : V ⊆ U) (group : ∀ a ∈ V,inGroup (p a) w k J r n) :
    Club p w V k r (reused i j M) := by
  refine ⟨hi,small,h.lowFee,fun a ha => (group a ha).hit,?_⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact h.lowFee
  obtain ⟨_,m,sm⟩ := h.mark (sub (st ha))
  obtain ⟨x,l,t,e⟩ := (group a (st ha)).hit
  have pos := size_pos r
  have v : markAt (p a) w (i+1+(k-(i+1))) r x := by
    rw [Nat.add_sub_of_le order]
    exact ⟨l,by omega,e⟩
  have late := (laterOuter m h.width sm v (by omega)).1
  exact h.returnSite (st.trans sub) (y:=(p a).site (k+1+r))
    (fun x hx => eq x hx a ha) (by omega) (by unfold lag;omega)
theorem InteriorClub.sleep (h : InteriorClub p w U i j M) (lo : 28 ≤ i) (hi : i < 32)
    (sub : V ⊆ U) {a : X} (ha : a ∈ V) : Models (p a) w 32 .dark := by
  obtain ⟨_,m,sm⟩ := h.mark (sub ha)
  refine ⟨trivial,?_⟩
  intro d hd
  exact afterSilent m h.width sm (by omega : i < 32+d) (by omega)
theorem InteriorClub.restrict (h : InteriorClub p w U i j M) (sub : V ⊆ U) : InteriorClub p w V i j M :=
  ⟨h.first,h.width,h.low,fun a ha => h.hit a (sub ha),fun _ s => h.one _ (s.trans sub)⟩
end
#print axioms InteriorClub.ticket
#print axioms InteriorClub.cross
#print axioms windowInteriorClub
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754
