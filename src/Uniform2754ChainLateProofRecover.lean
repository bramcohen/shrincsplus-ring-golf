import Uniform2754ChainLateProofTree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths

theorem labelData {x y : Ticket} {v : Label k j} (h : hasLabel x y v) :
    singleEnd k x y j v.val.stop ∧ labelAt k j x y v.val.stop = v.val := by
  refine ⟨(mem_filter.mp h.1).2,?_⟩
  have e := congrArg Subtype.val h.2
  change labelAt k j x y (v.val.stop%(j+2)) = v.val at e
  rwa [Nat.mod_eq_of_lt (stopLe v)] at e

theorem slotRead {x y : Ticket} {v : Label k j} (h : hasLabel x y v)
    (b : Fin 11) (i : Fin 4) (le : 4*b.val+i.val ≤ j) :
    cutEvent k x y v.val.stop (4*b.val+i.val) = (v.val.rows b).run.atSlot i.val := by
  obtain ⟨m,eq⟩ := labelData h
  have off := m.2.1
  have e := congrArg (fun z => z.rows b) eq
  change (labelAt k j x y v.val.stop).rows b = v.val.rows b at e
  rw [← e]
  simp only [labelAt,dif_pos off]
  exact (shapeAt k x y (4*b.val) v.val.stop j off).choose_spec.2 i.val i.isLt le

theorem passAt {A : Passage} {p : Path} {m t : ℕ}
    (h : passes A t (p.site t) (Reentry.read p t m)) (i : ℕ) (lo : t ≤ i) (hi : i < t+m) :
    A i (p.site i) (p.dir i) := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    rw [passes] at h
    have first : Reentry.read p t (m+1) 0 = p.dir t := by simp [Reentry.read]
    rw [first] at h
    by_cases e : t=i
    · subst i; exact h.1
    have tail : (fun a : Fin m => Reentry.read p t (m+1) a.succ) =
        Reentry.read p (t+1) m := by
      funext a
      unfold Reentry.read
      congr 1
      simp
      omega
    rw [tail,← Path.follows] at h
    exact ih h.2 (by omega) (by omega)

def traced (x y : Ticket) (v : Label k j) :=
  rootAllowed x v ((Event.path k y).site 0) ∧
  ∀ t, t < v.val.stop → arcAllowed x v t ((Event.path k y).site t) ((Event.path k y).dir t)

theorem traceRows {x y : Ticket} {v : Label k j} (a : traced x y v)
    (hj : j < 44) (z : Ticket) (hz : hasLabel x z v) :
    cutEvent k x y v.val.stop = cutEvent k x z v.val.stop := by
  funext t
  by_cases lt : t < v.val.stop
  · obtain ⟨u,hu,s,d⟩ := a.2 t lt
    have l := (labelData hz).1.1
    let b : Fin 11 := ⟨t/4,by omega⟩
    let i : Fin 4 := ⟨t%4,by omega⟩
    have eq : 4*b.val+i.val = t := by unfold b i;simp;omega
    have same := (slotRead hu b i (by omega)).trans (slotRead hz b i (by omega)).symm
    rw [eq] at same
    refine Eq.trans ?_ same
    simp only [cutEvent,if_pos lt,Reentry.event,s,d]
  · simp [cutEvent,lt]
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths

theorem finalTrace {x y : Ticket} {v : Label k j} (a : traced x y v) :
    ∃ z, hasLabel x z v ∧ singleEnd k x y j v.val.stop ∧
      rawFactor k x y j v.val.stop = rawFactor k x z j v.val.stop := by
  suffices e : ∃ z, hasLabel x z v ∧
      (Event.path k z).site v.val.stop = (Event.path k y).site v.val.stop ∧
      (0 < v.val.stop → (Event.path k z).site (v.val.stop-1) = (Event.path k y).site (v.val.stop-1) ∧
        (Event.path k z).dir (v.val.stop-1) = (Event.path k y).dir (v.val.stop-1)) by
    obtain ⟨z,hz,s,d⟩ := e
    have m := (labelData hz).1
    refine ⟨z,hz,?_,?_⟩
    · by_cases l : 0 < v.val.stop
      · simpa only [singleEnd,together,directObservation,s,(d l).1,(d l).2,
          show v.val.stop-1+1 = v.val.stop by omega] using m
      · exact ⟨m.1,fun lt eq => m.2.1 lt (s.trans eq),Or.inl (by omega)⟩
    · simp only [rawFactor,together,face,s]
      repeat' first | rfl | exact Subsingleton.elim _ _ | congr 1
  by_cases l : 0 < v.val.stop
  · obtain ⟨z,hz,s,d⟩ := a.2 (v.val.stop-1) (by omega)
    refine ⟨z,hz,?_,fun _ => ⟨s,d⟩⟩
    have e := (Event.path k z).follows (v.val.stop-1)
    rw [s,d,← (Event.path k y).follows,show v.val.stop-1+1=v.val.stop by omega] at e
    exact e
  · obtain ⟨z,hz,s⟩ := a.1
    exact ⟨z,hz,by rw [show v.val.stop=0 by omega];exact s,fun p => (l p).elim⟩

theorem traceSignal {x y : Ticket} {v : Label k j} (a : traced x y v) (z : Ticket)
    (hz : hasLabel x z v) : signal k x y v.val.stop = signal k x z v.val.stop := by
  funext t
  by_cases l : t < v.val.stop
  · obtain ⟨u,hu,s,d⟩ := a.2 t l
    have e := (labelData hu).2.trans (labelData hz).2.symm
    have eq : signal k x u v.val.stop t = signal k x z v.val.stop t :=
      congrArg (fun c => c.signals t) e
    refine Eq.trans ?_ eq
    simp only [signal,together,directObservation,Path.follows,s,d]
    repeat' first | rfl | exact Subsingleton.elim _ _ | congr 1
  · have ne : v.val.stop ≠ t+1 := by omega
    simp [signal,l,ne]

theorem recoverLabel {x y : Ticket} {v : Label k j} (a : traced x y v) (hj : j < 44) :
    hasLabel x y v := by
  obtain ⟨z,hz,m,fee⟩ := finalTrace a
  have h := (labelData hz).1
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (stopLe v),m⟩,?_⟩
  apply Subtype.ext
  change labelAt k j x y (v.val.stop % (j+2)) = v.val
  rw [Nat.mod_eq_of_lt (stopLe v)]
  refine Eq.trans ?_ (labelData hz).2
  unfold labelAt
  rw [fee,traceSignal a z hz]
  congr 1
  funext b
  rw [dif_pos m.2.1,dif_pos h.2.1]
  apply congrArg Choice.plain
  apply pickSame
  simp only [traceRows a hj z hz]


theorem rateExact (x : Ticket) (v : Label k j) (hj : j < 44) :
    labelRate k j x v = routeRate x v := by
  apply le_antisymm (routeUpper x v hj)
  have lt := stopLe v
  have h : v.val.stop ≤ 44 := by omega
  rw [prefixRate x v h,avgProd]
  unfold routeRate
  apply avgMono
  intro u
  by_cases root : rootAllowed x v (startSite k u)
  · rw [if_pos root,← propagateEq]
    apply avgMono
    intro w
    let y := liftHead k h (u,w)
    have z : (Event.path k y).site 0 = startSite k u := by
      apply Fin.ext
      have g := congrArg Fin.val (congrArg Prod.fst (liftEq k h (u,w)))
      exact g
    have d : Reentry.read (Event.path k y) 0 v.val.stop = w := by
      funext i
      unfold Reentry.read
      rw [zero_add]
      exact congrFun (congrArg Prod.snd (liftEq k h (u,w))) i
    split
    · rename_i ok
      have a : traced x y v := by
        refine ⟨by rw [z];exact root,fun i hi => ?_⟩
        have f : passes (arcAllowed x v) 0 ((Event.path k y).site 0)
            (Reentry.read (Event.path k y) 0 v.val.stop) := by rw [z,d];exact ok
        exact passAt f i (by omega) (by omega)
      exact le_of_eq (if_pos (recoverLabel a hj)).symm
    · split <;> norm_num
  · rw [if_neg root]
    refine le_trans (avgConst (A := Bits v.val.stop) 0).ge ?_
    apply avgMono
    intro w
    split <;> norm_num
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
