import Alias29PinFlexDelay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u : ℕ} {key : X → Fin u} {U : Finset X} {v : Status} {M : ℚ}
def normalize (v : Status) := if v.live then Status.centered else Status.pending
def assigned (v : Status) (M : ℚ) := if v.live then M else M*density v
def basicWeight (v : Status) (M : ℚ) (b : Bool) := if b then assigned v M else M
theorem normalLive (v : Status) : (normalize v).live=v.live := by cases v <;> rfl
theorem assignedNN (v : Status) (h : 0 ≤ M) : 0 ≤ assigned v M := by
  unfold assigned density;split <;> positivity
variable (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v)
include old
theorem stampAge (nv : v.live=false) {e : Pin} (hs : stamp w e) {c : Column}
    {x : X} (hx : x ∈ U) (hit : extendedSite (p x) c e.1=e.2) :
    oldEnough (min e.1 44) v := by
  cases v with
  | pending => trivial
  | centered => contradiction
  | released a i rad mark =>
    obtain ⟨d,j,bj,z,lz,uz,rfl⟩ := hs
    obtain ⟨_,ha,hi,ok,k,_⟩ := old.2
    have rel := k _ hx
    have hr := ok.1
    change 4*a+i+1+8 ≤ min (36+d.val+1+j) 44
    by_cases high : 44 ≤ 36+d.val+1+j
    · omega
    change extendedSite (p x) c (36+d.val+1+j)=target (frame w (36+d.val)) j z at hit
    rw [extendedSite,if_pos (by omega : 36+d.val+1+j≤44)] at hit
    have m : markAt (p x) w (36+d.val) j z := by
      have := size_pos j
      refine ⟨lz,by omega,?_⟩
      change (frame w (36+d.val)).atSite j ((p x).site (36+d.val+1+j)) (1024+z)
      rw [hit];exact atTarget ..
    have := (Partial.limits (i:=36+d.val) (j:=j) (x:=z)
      (rev:= !w.dir (36+d.val)) (by omega) rel m).1 (by omega)
    omega
include hu hw
theorem fees {t : ℕ} (lo : 36≤t) (hi : t≤44) {T : Finset X} (sub : T ⊆ U)
    (age : ∀ x ∈ T,v.live=false → oldEnough t v)
    (bound : (T.card:ℚ) ≤ M * startPin u 9 t v) :
    (T.card:ℚ) ≤ assigned v M := by
  have m := Paired.totalHistory hu hw old
  have h := (Nat.cast_nonneg _).trans m
  cases e : v.live with
  | true =>
    rw [assigned,if_pos e]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans m
  | false =>
    rcases T.eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,card_empty,Nat.cast_zero];exact assignedNN v h
    rw [assigned,if_neg (by simp [e])]
    exact bound.trans (mul_le_mul_of_nonneg_left (pinCap hu old lo hi (age x hx e)) h)
#print axioms fees
#print axioms stampAge

end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u : ℕ} {key : X → Fin u} {U : Finset X} {v : Status} {M : ℚ}
theorem basic (hu : Width u) (hw : (w.site 0).val < u) (old : Paired.History p key w U 9 M v) :
    Input p w U (normalize v) (basicWeight v M) := by
  have m := Paired.totalHistory hu hw old
  have n := (Nat.cast_nonneg _).trans m
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold normalize;split <;> simp
  · intro b;cases b
    · exact n
    exact assignedNN v n
  · intro x hx;rw [normalLive];exact old.1 x hx
  · intro r hr hc
    rw [normalLive] at hc
    have z : ((pool p w U r).card:ℚ) ≤ M*ordinaryFee u v r :=
      ordinaryCount hu hw old (filter_subset _ _) hr hc (fun _ hx => (mem_filter.mp hx).2)
    rcases (pool p w U r).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · rw [empty,card_empty,Nat.cast_zero]
      apply mul_nonneg (by unfold bits8; positivity)
      unfold basicWeight;split
      · exact assignedNN v n
      exact n
    obtain ⟨m1,m2⟩ := mem_filter.mp hx
    have e := endAge old m1 (w:=w) (r:=r) m2
    refine z.trans ((mul_le_mul_of_nonneg_left (runCap hu old hr e) n).trans ?_)
    by_cases l : r.toll=1
    · have g : v.live=false := by
        have a := e l
        cases v <;> first | rfl | contradiction
      simp only [simpleRun,l,if_true,basicWeight,assigned,g,Bool.false_eq_true,if_false,decide_true]
      exact le_of_eq (by ring)
    simp [simpleRun,l,basicWeight,mul_comm]
  · intro y _
    change ((U.filter fun x => (p x).site 44=y).card:ℚ) ≤ assigned v M
    refine fees hu hw old (t:=44) (by decide) le_rfl (filter_subset _ _) ?_ ?_
    · intro _ _ nv
      cases v with
      | pending => trivial
      | centered => exact nomatch nv
      | released a i rad mark =>
        have ha := old.2.2.1
        have hi := old.2.2.2.1
        change 4*a+i+1+8 ≤ 44
        omega
    exact sparseCount (initialPin hw old (filter_subset _ _) (readyLate old (t:=44) (by decide))
      le_rfl (y:=y) (fun _ hx => (mem_filter.mp hx).2))
  intro e he
  have l : 36≤e.1 := by obtain ⟨d,j,_,z,_,_,rfl⟩ := he; simp [letter];omega
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  have h (c : Column) :
      (((U.filter fun x => extendedSite (p x) c e.1=e.2).card):ℚ) ≤ assigned v M :=
    fees hu hw old (by omega : 36 ≤ min e.1 44) (min_le_right _ _) (filter_subset _ _)
      (fun _ hx nv => stampAge old nv he (c:=c) (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      (endMark hw old (filter_subset _ _) l (c:=c) (fun _ hx _ hy =>
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  simp only [sum_boole,basicWeight,if_true]
  refine (sum_le_sum (fun c _ => h c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms basic

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
