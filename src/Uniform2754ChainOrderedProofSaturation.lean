import Uniform2754ChainOrderedProofEdgeGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

theorem fullClosed (w : Ticket) (c : Col) (r : ℕ) (lt : r ≤ 44)
    {ref : Ticket} (ok : frozen k r ref w) : frozen k r ref (finishColumn k w c) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,(finishDigits k w c).trans ok.2.2⟩
  · exact (paintSite k w _ c (ht.trans lt)).trans (ok.1 t ht)
  exact (paintTurn k w _ c (lt_of_lt_of_le ht lt)).trans (ok.2.1 t ht)

theorem stableEnd (gen : generated v b) (i : Fin n) (w : Ticket) (c : Col)
    (ok : v.H i w) : v.H i (finishColumn k w c) := by
  obtain ⟨hj,a,f,s,_,_,rfl⟩ := gen
  change (s i).H w at ok
  change (s i).H _
  cases eq : (s i) with
  | unused off clear =>
    rw [eq] at ok
    change Event.owner k (finishColumn k w c) ≠ Event.owner k x
    rw [(finishPast k w c hj.1).owner]
    exact ok
  | follow same => rw [eq] at ok;exact fullClosed w c _ hj.1 ok
  | gone r d gone => rw [eq] at ok;exact fullClosed w c r (gone.2.1.trans hj.1) ok

theorem slotFinish (w : Ticket) (c : Col) (le : d ≤ 45) (same : 44<d → c.1=(columnAt k w).1) :
    (Event.path k (finishColumn k w c)).site d=(Event.path k w).site d := by
  by_cases early : d ≤ 44
  · exact paintSite k w _ c early
  have eq := same (by omega)
  have dir : (Event.path k (finishColumn k w c)).dir 44=(Event.path k w).dir 44 := by
    change (draw k (finishColumn k w c)).2.2.1.1=(columnAt k w).1
    rw [finishDraw];exact eq
  rw [show d=44+1 by omega,(Event.path k (finishColumn k w c)).follows 44,(Event.path k w).follows 44,dir,
    show (Event.path k (finishColumn k w c)).site 44=(Event.path k w).site 44 from paintSite k w _ c le_rfl]

theorem markedClosed {b' : Bucket n} (gen : generated v b') (e : realization k x j (span j) b xs)
    (i : Fin n) (bound : ∀ z ∈ xs,z.key=i → j+1+z.i ≤ d) :
    closedAt k d (batchOf (marked v xs i)) := by
  intro w hw c he
  rw [takeTicket] at hw ⊢
  refine ⟨stableEnd v gen i w c hw.1,?_⟩
  intro z mz eq
  have l : z.i < min 11 (45-j) := (Cover.Band.Trail.after _ e z mz).1.1
  unfold matchesAt
  rw [slotFinish w c (by omega) (fun q => he (q.trans_le (bound z mz eq)))]
  exact hw.2 z mz eq

variable {g : ℕ}
def carriedColumn (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (w : Ticket) : Col :=
  ((carry k x p g w).dir 44,(carry k x p g w).dir 45,(columnAt k w).2.2)

def carriedTag (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (w : Ticket) :=
  ((carry k x p g w).site 44,carriedColumn k x p g w)

theorem rankSeparation (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (limit : p.val+1+g ≤ 45) :
    separates k (p.val+1+g) (carriedColumn k x p g) := by
  intro w z eq
  simp only [carriedColumn,Prod.mk.injEq] at eq
  refine ⟨?_,Prod.ext ?_ eq.2.2⟩
  · by_cases early : p.val+1+g ≤ 44
    · right
      change Event.turn w 44 = Event.turn z 44
      have q := eq.1
      rw [carryDir _ _ _ _ _ early,carryDir _ _ _ _ _ early] at q
      split at q <;> simpa using q
    exact Or.inl (by omega)
  change Event.turn w 45 = Event.turn z 45
  have q := eq.2.1
  rw [carryDir _ _ _ _ _ limit,carryDir _ _ _ _ _ limit] at q
  split at q <;> simpa using q

theorem rankSite (w : Ticket) (c : Col) :
    (carry k x p g (finishColumn k w c)).site 44=(carry k x p g w).site 44 := by
  have stable (i : ℕ) (hi : i≤44) :
      (carry k x p g (finishColumn k w c)).site i=(carry k x p g w).site i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Path.follows,Path.follows,ih (by omega)]
      apply congrArg
      by_cases h : p.val+1+g ≤ i
      · rw [carryDir _ _ _ _ _ h,carryDir _ _ _ _ _ h,
          show Event.turn (finishColumn k w c) i=Event.turn w i from paintTurn k w _ c hi]
      simp [carry,walk,travel,show i<p.val+1+g by omega]
  exact stable _ le_rfl
#print axioms rankSeparation
#print axioms rankSite

theorem shadowStart (w : Ticket) :
    (carry k x p g w).site (p.val+1)=(Event.path k x).site (p.val+1) := by
  have z := walking (j:=p.val) (k:=k) (x:=x) (Event.path k w) false
    (!((firstFrame k x p.val).turnBit (Event.turn w (p.val+1+g)))) (Nat.zero_le g)
  simp only [Nat.add_zero,size,pow_zero,Bool.toNat_false,Nat.cast_zero,sub_zero] at z
  exact samePoint z (anchor k x p.val)

theorem closeOnly {a w : Path} {t : ℕ} (e : a.site t = w.site t)
    (lo : 38≤t) (hi : t≤44) (hit : Touches (a.site 44) (w.site 44)) : a.site 44=w.site 44 := by
  have init : Geometry.same 0 (((a.site t).val:ℤ)-(w.site t).val) := by rw [e,sub_self];rfl
  have u := physicalGap (unitTape a) w t (44-t) () init
  rw [Nat.add_sub_of_le hi] at u
  obtain ⟨v,z,l,h,ll,hh,q⟩ := u
  have sz := size_mono (show 44-t≤6 by omega)
  change size (44-t) ≤ 64 at sz
  rw [mul_zero,zero_add] at q
  have t0 := supportSeparated (touchSupport hit) q (by omega) (by omega)
  rw [t0] at q
  apply Fin.ext
  change Geometry.same 0 (((a.site 44).val:ℤ)-(w.site 44).val) at q
  unfold Geometry.same at q
  omega

theorem shadowSiteMass {H : Ticket → Prop} (free : Exposed k (p.val+1+g) H)
    (lo : 40 ≤ p.val) (s : Site) (U : Finset Ticket) (sub : U ⊆ batchOf H)
    (same : ∀ a ∈ U, (carry k x p g a).site 44=s) :
    (U.card:ℚ) ≤ ((batchOf H).card:ℚ)*(1/2^(44-(p.val+1+g))) := by
  by_cases hi : p.val+1+g ≤ 44
  · apply sparseCount (p:=carry k x p g) (d:=44)
    refine fixedLater (sparseCarry free) sub hi le_rfl (by omega) ?_
      (fun a ha b hb => (same _ ha).trans (same _ hb).symm)
    intro a _ b _
    have site (y : Ticket) : (firstFrame k x p.val).atSite g
        ((carry k x p g y).site (p.val+1+g)) (size g - Bool.toNat false) :=
      walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
        (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (le_refl g)
    exact samePoint (site a) (site b)
  rw [show 44-(p.val+1+g)=0 by omega,pow_zero,div_one,mul_one]
  exact Nat.cast_le.mpr (card_le_card sub)

def endRate (p : Fin 44) (g : ℕ) : ℚ := 2^(p.val+1+g-44)/2^(44-(p.val+1+g))

theorem shadowPrice {H : Ticket → Prop} (free : Exposed k (p.val+1+g) H)
    (ready : closedAt k (p.val+1+g) (batchOf H))
    (lo : 40 ≤ p.val) (limit : p.val+1+g ≤ 45) (s : Site × Col) :
    (((batchOf H).filter fun a => carriedTag k x p g a=s).card:ℚ) ≤
      ((batchOf H).card:ℚ)*endRate p g/Fintype.card Col := by
  let U := (batchOf H).filter fun w => (carry k x p g w).site 44=s.1
  have closed : closedAt k (p.val+1+g) U := by
    intro w hw c h
    exact mem_filter.mpr ⟨ready w (mem_filter.mp hw).1 c h,(rankSite w c).trans (mem_filter.mp hw).2⟩
  have cost := shadowSiteMass (x:=x) free lo s.1 U (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  refine le_trans (inspectColumn _ (rankSeparation k x p g limit) closed ?_ ?_) ?_
  · intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem,congrArg Prod.fst eq⟩
  · intro w hw y hy
    exact congrArg Prod.snd ((mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right cost (by positivity))
    (le_of_eq (by unfold endRate;ring))
#print axioms shadowPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
