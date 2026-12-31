import Alias29ContactsTail
import Alias29ContactsEnvelope
import Alias29ContactsPairTwoCaps
import Alias29ContactsKeys
import Alias29Alphabet
import Alias29HeaderMixture
import Alias29HeaderUniform
import Alias29ContactsMix
import Alias29HeaderPaths
import Alias29ContactsRun
import RootFundPrior
import RootFitsStages
import Alias29ContactsSegment
import Alias29ContactsStage
import RootFundRetry
import Alias29ContactsAdvance
import Alias29ContactsPhysical
import Alias29ContactsQuote
import Alias29ContactsGuard
import Alias29FastRows
import Uniform2754TransportObserved
import Wire131
import Bucket
import Uniform2754TransportQueueSiteSearch
import Alias29Blocks
-- measurement only, never merge: w22-ktc-B032-476ba3f8db-1231
set_option debug.skipKernelTC true
set_option profiler true
set_option profiler.threshold 100
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem nearby {x r : Site} (h : r ∈ regions x) :
    Support ((r.val:ℤ)-x.val) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  simp only [shifts,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨512,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-512,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨513,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-513,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨1024,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-1024,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Stage}

def countSite (p : X → Path) (S : Finset X) (r : Site) :=
  (S.filter (fun x => (p x).site 44=r)).card

def distribution (p : X → Path) (S : Finset X) (M : ℚ) (center r : Site) :=
  countSite p S r / M + if r=center+1 then 1-S.card/M else 0

theorem validGuard (g : Stage) : (g.live.toNat:ℚ) + 6*g.guardRate ≤ 1 := by
  cases g with
  | pending | centered => norm_num [Stage.live,Stage.guardRate]
  | released a i wide mark =>
    cases mark <;> simp only [Stage.live,Stage.guardRate,terminalRate] <;>
      split_ifs <;> norm_num

theorem terminalLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) :
    Bounds (w.site 44) (distribution p S M (w.site 44)) g.live.toNat g.guardRate ∧
    ∀ r, (countSite p S r:ℚ) ≤ M*distribution p S M (w.site 44) r := by
  have m := totalHistory hu hw old
  have nz := (Nat.cast_nonneg S.card).trans m
  have f : (S.card:ℚ)/M ≤ 1 := div_le_one_of_le₀ m nz
  have pos (r : Site) : 0 ≤ (if r=w.site 44+1 then 1-S.card/M else 0) := by
    split <;> linarith
  have c (r : Site) : (countSite p S r:ℚ) ≤ S.card := by
    exact_mod_cast card_filter_le S (fun x => (p x).site 44=r)
  have e : w.site 44 ≠ w.site 44+1 := by
    intro q
    have : (0:Site)=1 := add_left_cancel ((add_zero _).trans q)
    contradiction
  refine ⟨⟨fun r => add_nonneg (by positivity) (pos _),?_,?_,?_,validGuard _⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun x => (p x).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · rw [distribution,if_neg e,add_zero]
    by_cases h : g.live=true
    · rw [h,Bool.toNat_true,Nat.cast_one]
      exact div_le_one_of_le₀ ((c _).trans m) nz
    have z : countSite p S (w.site 44)=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact h ((old.1 x a).mp b)
    rw [z,Nat.cast_zero,zero_div];positivity
  · intro r h
    have z := regionEnd (w.site 44)
    have ne : r ≠ w.site 44+1 := by intro eq;subst r;exact z.2 h
    have nr : r ≠ w.site 44 := by intro eq;subst r;exact z.1 h
    rw [distribution,if_neg ne,add_zero]
    by_cases a : M=0
    · rw [a,div_zero];exact g.guardPos
    apply (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm a))).mpr
    rw [mul_comm]
    exact chargedTail hu hw old (filter_subset (fun x => (p x).site 44=r) S) r nr (nearby h)
      (fun _ hx => (mem_filter.mp hx).2)
  · intro r
    rw [distribution,mul_add]
    by_cases a : M=0
    · rw [a,zero_mul,zero_mul,add_zero];exact (c r).trans (m.trans a.le)
    rw [mul_div_cancel₀ _ a]
    exact le_add_of_nonneg_right (mul_nonneg nz (pos _))
#print axioms terminalLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def orient (x : Site) (u v : Bool) (w : GuardWord) : End := ⟨x,u,v,w⟩

theorem t000 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 false false b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t001 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 false true b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t002 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t003 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t010 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 false false b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t011 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 false true b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t012 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t013 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t020 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t021 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t022 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 true false b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t023 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 true true b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t030 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t031 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t032 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 true false b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t033 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 true true b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t100 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t101 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t102 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 true false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t103 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 true true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t110 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t111 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t112 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 true false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t113 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 true true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t120 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t121 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t122 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t123 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t130 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t131 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t132 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t133 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t200 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t201 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t202 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 true false b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t203 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 true true b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t210 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t211 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t212 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 true false b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t213 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 true true b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t220 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 false false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t221 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 false true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t222 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t223 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t230 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 false false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t231 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 false true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t232 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t233 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t300 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 false false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t301 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 false true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t302 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 true false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t303 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 true true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t310 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 false false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t311 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 false true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t312 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 true false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t313 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 true true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t320 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t321 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t322 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 true false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t323 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 true true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t330 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t331 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t332 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 true false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t333 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 true true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t400 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 false false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t401 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 false true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t402 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t403 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t410 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 false false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t411 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 false true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t412 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t413 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t420 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 false false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t421 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 false true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t422 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 true false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t423 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 true true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t430 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 false false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t431 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 false true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t432 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 true false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t433 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 true true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t500 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t501 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t502 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 true false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t503 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 true true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t510 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t511 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t512 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 true false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t513 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 true true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t520 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 false false b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t521 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 false true b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t522 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t523 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t530 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 false false b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t531 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 false true b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t532 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t533 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t600 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t601 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t602 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t603 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t610 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t611 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t612 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t613 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t620 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 false false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t621 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 false true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t622 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t623 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t630 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 false false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t631 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 false true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t632 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t633 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def directional (x : Site) (a b : GuardWord) : Nat :=
  ∑ u : Bool, ∑ v : Bool, ∑ y : Bool, ∑ z : Bool,
    rebate (countBoth (orient 0 u v a) (orient x y z b))

theorem subtotal0 (a b : GuardWord) :
    directional 0 a b = 4 * rebate (g0 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g1 a.a a.b a.c b.a b.b b.c) + 8 * rebate (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t000,t001,t002,t003,t010,t011,t012,t013,t020,t021,t022,t023,t030,t031,t032,t033]
  ring

theorem subtotal1 (a b : GuardWord) :
    directional 1536 a b = 12 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g4 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g7 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t100,t101,t102,t103,t110,t111,t112,t113,t120,t121,t122,t123,t130,t131,t132,t133]
  ring

theorem subtotal2 (a b : GuardWord) :
    directional 1024 a b = 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g8 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g9 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g10 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t200,t201,t202,t203,t210,t211,t212,t213,t220,t221,t222,t223,t230,t231,t232,t233]
  ring

theorem subtotal3 (a b : GuardWord) :
    directional 512 a b = 3 * rebate (g4 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t300,t301,t302,t303,t310,t311,t312,t313,t320,t321,t322,t323,t330,t331,t332,t333]
  ring

theorem subtotal4 (a b : GuardWord) :
    directional 1537 a b = 3 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t400,t401,t402,t403,t410,t411,t412,t413,t420,t421,t422,t423,t430,t431,t432,t433]
  ring

theorem subtotal5 (a b : GuardWord) :
    directional 1025 a b = 4 * rebate (g2 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g10 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g8 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g9 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t500,t501,t502,t503,t510,t511,t512,t513,t520,t521,t522,t523,t530,t531,t532,t533]
  ring

theorem subtotal6 (a b : GuardWord) :
    directional 513 a b = 12 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t600,t601,t602,t603,t610,t611,t612,t613,t620,t621,t622,t623,t630,t631,t632,t633]
  ring
end Short2755.Primary.RootGame.Alias29.FastPairs
end
section
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def scoreF (d : Site) (i j : Key) := directional d (word i) (word j)
def groupedPrice (f : Site → Key → Key → Nat) (d : Site) : Nat :=
  ∑ i : Rank, ∑ j : Rank, f d i.1 j.1
abbrev groupPrice := groupedPrice scoreF

theorem readRow (i n : Nat) : row i n = ∑ j ∈ range n, term i j := by
  induction n with
  | zero => simp [row]
  | succ n ih => rw [row,sum_range_succ,ih,add_comm]
theorem readBlock (n : Nat) : block 0 n = ∑ i ∈ range n, row i 165 := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,sum_range_succ,ih,add_comm,Nat.zero_add]

theorem unpackShape (a b : GuardWord) :
    combine a.a a.b a.c b.a b.b b.c = directional 0 a b +
    18446744073709551616 * ∑ d ∈ shifts,directional d a b := by
  have e (f : Site → Nat) : ∑ d ∈ shifts,f d =
      f 512 + (f 1537 + (f 513 + (f 1536 + (f 1024 + f 1025)))) := by
    unfold shifts
    rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
        sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [e (fun d => directional d a b),subtotal0,subtotal1,subtotal2,subtotal3,subtotal4,
    subtotal5,subtotal6,combine]
  ring

theorem unpackTerm (i j : Key) :
    term i j = weight i * (weight j * (directional 0 (word i) (word j) +
      18446744073709551616 * ∑ d ∈ shifts,directional d (word i) (word j))) := by
  rw [←unpackShape,←multiplicityEq,←multiplicityEq,←mul_assoc]
  change term i j = (multiplicity i * multiplicity j) *
    combine (aa i) (bb i) (cc i) (aa j) (bb j) (cc j)
  unfold term
  dsimp only
  split
  · rename_i e;rw [e,zero_mul]
  · rfl

theorem fromWeights (f : Key → Nat) :
    (∑ i : Key, weight i * f i) = ∑ i : Rank, f i.1 := by
  rw [Fintype.sum_sigma]
  simp

theorem weightsTwo (f : Key → Key → Nat) :
    (∑ i : Rank, ∑ j : Rank, f i.1 j.1) =
      ∑ i : Key, ∑ j : Key, weight i * (weight j * f i j) := by
  rw [←fromWeights (fun i => ∑ j : Rank, f i j.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [←fromWeights (f i),mul_sum]

theorem rearrange {I : Type} [Fintype I] (f : Site → I → I → Nat) (v : Nat) :
    (∑ i, ∑ j, f 0 i j) + v*(∑ d ∈ shifts, ∑ i, ∑ j,f d i j) =
      ∑ i, ∑ j, (f 0 i j + v*(∑ d ∈ shifts, f d i j)) := by
  rw [sum_comm (s:=shifts),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=shifts),mul_sum,←sum_add_distrib]


theorem readNatural (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n,f i.val) = ∑ i ∈ range n,f i := Fin.sum_univ_eq_sum_range _ _

theorem table (f : Key → Key → Nat) (h : ∀ i j, f i j = term i.val j.val) :
    (∑ i,∑ j,f i j) = block 0 165 := by
  refine Eq.trans ?_ (readBlock _).symm
  refine Eq.trans ?_ (readNatural 165 (fun i => row i 165))
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (readRow i.val 165).symm
  refine Eq.trans ?_ (readNatural 165 (term i.val))
  exact sum_congr rfl fun j _ => h i j

theorem oriented (f : Site → Key → Key → Nat) (v : Nat)
    (h : ∀ i j : Key, term i.val j.val = weight i * (weight j *
      (f 0 i j + v*∑ d ∈ shifts,f d i j))) :
    groupedPrice f 0 + v * ∑ d ∈ shifts, groupedPrice f d =
    71034368512 + 18446744073709551616 * 129751688324 := by
  let g := fun i j => f 0 i j + v*∑ d ∈ shifts,f d i j
  have r := rearrange (fun d (i j : Rank) => f d i.1 j.1) v
  have t := table (fun i j => weight i * (weight j * g i j)) (fun i j => (h i j).symm)
  exact r.trans ((weightsTwo g).trans (t.trans pairCounts))

theorem packedDiscount : groupedPrice scoreF 0 +
    18446744073709551616 * ∑ d ∈ shifts, groupedPrice scoreF d =
    71034368512 + 18446744073709551616 * 129751688324 := by
  exact oriented scoreF 18446744073709551616 unpackTerm
#print axioms packedDiscount
theorem lowBound (f : Site → Key → Key → Nat) (h : ∀ i j, f 0 i j ≤ 2*(2*(2*(2*(1020*1020))))) : groupedPrice f 0 < 18446744073709551616 := by
  have cap {I : Type} [Fintype I] (n z : Nat) (sz : Fintype.card I=n) (f : I → Nat)
      (h : ∀ i, f i ≤ z) : (∑ i,f i) ≤ n*z := by
    apply le_trans (sum_le_sum (fun i _ => h i))
    rw [sum_const,card_univ,sz,smul_eq_mul]
  unfold groupedPrice
  exact lt_of_le_of_lt (cap 255 (255*(2*(2*(2*(2*(1020*1020)))))) cardRank _
    (fun _ => cap 255 _ cardRank _ (fun _ => h _ _))) (by decide)

theorem lowerComponent : groupedPrice scoreF 0 < 18446744073709551616 := by
  refine lowBound scoreF ?_
  intro i j
  unfold scoreF directional
  have upper (a b : End) : rebate (countBoth a b) ≤ 1020*1020 := by
    unfold rebate
    by_cases e : countBoth a b ≤ 1020
    · exact Nat.mul_le_mul e (Nat.sub_le ..)
    · rw [Nat.sub_eq_zero_of_le (by omega),mul_zero];omega
  have cap {I : Type} [Fintype I] (n z : Nat) (sz : Fintype.card I=n) (f : I → Nat)
      (h : ∀ i, f i ≤ z) : (∑ i,f i) ≤ n*z := by
    apply le_trans (sum_le_sum (fun i _ => h i))
    rw [sum_const,card_univ,sz,smul_eq_mul]
  have bt : Fintype.card Bool = 2 := Fintype.card_bool
  refine cap _ _ bt _ (fun _ => cap _ _ bt _ (fun _ =>
    cap _ _ bt _ (fun _ => cap _ _ bt _ (fun _ => upper _ _))))

theorem discounts : groupedPrice scoreF 0 = 71034368512 ∧
    (∑ d ∈ shifts, groupedPrice scoreF d) = 129751688324 := by
  have aux (a b : Nat) (e : a < 18446744073709551616)
      (h : a + 18446744073709551616 * b = 71034368512 + 18446744073709551616*129751688324) :
      a = 71034368512 ∧ b = 129751688324 := by omega
  exact aux (groupedPrice scoreF 0) (∑ d ∈ shifts, groupedPrice scoreF d) lowerComponent packedDiscount

#print axioms discounts
end Short2755.Primary.RootGame.Alias29.FastPairs
end
section
namespace Alias29.Header.Price
open Finset Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.PhysicalRanks
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def endpoint (x : ℕ) (r : Fin (2^27)) : Site :=
  ⟨(2^27*x + r.val)%2049,Nat.mod_lt _ (by decide)⟩

def suffix (x : ℕ) (y : Site) : ℚ :=
  ((univ.filter (fun r => endpoint x r = y)).card:ℚ)/2^27

theorem suffix_max (x : ℕ) (y : Site) : suffix x y ≤ 1/2048 := by
  have h : (univ.filter (fun r => endpoint x r = y)).card ≤ 65536 := by
    refine le_trans (b:=(range 65536).card) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun i => i.val/2048)
    · intro i _
      exact mem_range.mpr (by dsimp;omega)
    · intro i hi j hj e
      have eq := congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      change (2^27*x+i.val)%2049 = (2^27*x+j.val)%2049 at eq
      change i.val/2048 = j.val/2048 at e
      apply Fin.ext; omega
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℚ) ≤ 2^27)).trans
    (by norm_num)

theorem suffix_sum (x : ℕ) : ∑ y, suffix x y = 1 := by
  have e (y : Site) : suffix x y =
      ∑ r : Fin (2^27), if endpoint x r = y then (1:ℚ)/2^27 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    rfl
  simp_rw [e]
  rw [sum_comm]
  norm_num

theorem suffix_ok (z : Site) (x : ℕ) : Bounds z (suffix x) (1/2048) (1/2048) where
  pos y := by unfold suffix; positivity
  total := suffix_sum x
  center := suffix_max x z
  other y _ := suffix_max x y
  valid := by norm_num

def chargeSuffix {q : ℕ} (z : Site) (x : Fin q → ℕ) : ℚ :=
  moment z (fun i => suffix (x i)) 1

theorem charged {q : ℕ} (z : Site) (x : Fin q → ℕ)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    chargeSuffix z x ≤ guardTop q/(guardBot:ℚ) := by
  have h := (physicalPacked z (fun i => suffix (x i))
    (fun _ => 1/2048) (fun _ => 1/2048) (fun i => suffix_ok z _)).1
  rw [mixBinomial,Fintype.card_fin,show (7:ℚ)*(1/2048) = active by decide +kernel] at h
  exact h.trans (mixBound q mixPrice mixRange h0 h1 h2 h3)

def firstCount := ((List.range 255).filter (fun i =>
  _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.top i) 0 == 0)).length
theorem first : firstCount = 87 := by decide +kernel

abbrev Traces (k : Fin 3) (q : ℕ) := Fin q → Fin (volume (16*2^k.val))
def projected {k : Fin 3} {q : ℕ} (o : Fin (16*2^k.val)) (S : Finset (Traces k q)) (x : Site) :=
  (∑ v ∈ S, Price.iid (Price.uniform o).p v *
    ((chargeSuffix x (fun i => (v i).val):ℚ):ℝ)) * (firstCount/255:ℝ)

theorem conditional {q : ℕ} (k : Fin 3) (hq : q ≤ 98)
    (o : Fin (16*2^k.val)) (S : Finset (Traces k q)) (z : ℕ) (x : Site)
    (hs : ∀ v ∈ S, ∃ s : Stream q,
      Rooted s (16*2^k.val) ∧ s.z=z ∧ aligned s (Price.uniform o) s v)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    projected o S x ≤ (raw k q:ℝ) := by
  have hh := sampled k z o S hs hq
  have u : ∀ v : Traces k q, (chargeSuffix x (fun i => (v i).val):ℝ) ≤
      (guardTop q:ℝ)/guardBot := by
    intro v
    have h := (Rat.cast_le (K:=ℝ)).mpr (charged x (fun i => (v i).val) h0 h1 h2 h3)
    push_cast at h; exact h
  unfold projected raw
  rw [first]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (u v)
    (prod_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
#print axioms conditional
end
end Alias29.Header.Price
end
section
namespace Alias29.Header.Price
open Finset Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.PhysicalRanks (mixPrice)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
variable {q u : ℕ} {p : Tapes (Fin q)} {v : Fin q → Fin (volume u)}

/-- Fresh bits through physical layer 44 determine the guard position. -/
theorem fresh (r : reads p v) (i : Fin q) (w : Fin (2^27))
    (bits : ∀ j < 27, (p.dir i (17+j)).toNat = w.val/2^(26-j)%2) :
    p.pos i 44 = endpoint (v i).val w := by
  have all : ∀ j ≤ 27, (p.pos i (17+j)).val = (2^j*(v i).val+w.val/2^(27-j))%2049 := by
    intro j hj
    induction j with
    | zero =>
      rw [readSite r i 17 (by decide),Nat.div_eq_of_lt w.isLt]
      simp
    | succ j ih =>
      rw [← Nat.add_assoc,p.follows]
      simp only [Short2755.Primary.RootGame.Alias29.step,ih (by omega),bits j (by omega)]
      rw [show 27-(j+1)=26-j by omega,show 27-j=26-j+1 by omega,
        Nat.pow_succ 2 (26-j),← Nat.div_div_eq_div_mul,pow_succ' 2 j,mul_assoc]
      omega
  apply Fin.ext
  have e := all 27 le_rfl
  rw [Nat.sub_self,pow_zero,Nat.div_one] at e
  exact e

open Classical in
def feasible {k : Fin 3} (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) : Finset (Traces k q) :=
  univ.filter (possible o a)

def priceAt (k : Fin 3) (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) (x : Site) : ℚ :=
  (∑ w ∈ feasible q o a, (∏ _i : Fin q, (1:ℚ)/volume (16*2^k.val)) *
      chargeSuffix x (fun i => (w i).val)) * (firstCount/255)

theorem price_cast (k : Fin 3) (q : ℕ) (o : Fin (16*2^k.val)) (a : Bool) (x : Site) :
    (priceAt k q o a x:ℝ) = projected o (feasible q o a) x := by
  unfold priceAt projected iid
  push_cast
  rfl

open Classical in
theorem joint (k : Fin 3) (q : ℕ) (hq : q ≤ 98) (o : Fin (16*2^k.val)) (a : Bool) (x : Site)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    priceAt k q o a x ≤ raw k q := by
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [price_cast]
  have hu : 16*2^k.val ≤ 64 := by have hh := k.isLt;interval_cases k.val <;> decide
  exact conditional k hq o _ (2*o.val+a.toNat) x
    (fun _ hw => realize hu o a (mem_filter.mp hw).2) h0 h1 h2 h3
#print axioms joint
end
end Alias29.Header.Price
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 550000
set_option maxRecDepth 6000

/-- Boolean role identifies the outer of the two ordered assignments.
The direction d is the incoming target bit at the activation layer. -/
def pairSite (y : Site) (d outer : Bool) : Site :=
  ⟨(y.val + (if outer then (if d then 1023 else 1026) else (if d then 1024 else 1025))) % 2049,
   Nat.mod_lt _ (by decide)⟩

theorem innerSource (y : Site) (d : Bool) : pairSite y d false = source y (!d) := by
  apply Fin.ext;cases d <;> simp [pairSite,source] <;> omega

theorem siteFar {a w : Path} {t : ℕ} {d outer : Bool}
    (p : a.site t = pairSite (w.site t) d outer) : Far (unitTape a) w t () := by
  change alt _ _ (((a.site t).val:ℤ) - _)
  rw [p]
  refine ⟨if outer then (if d then -1 else 2) else (if d then 0 else 1),?_,?_,?_⟩
  all_goals cases outer <;> cases d <;> simp [Geometry.same,pairSite] <;> omega

theorem prescribedSite {H : Type} {p : Tapes H} {w : Path} {t : ℕ} {h : H}
    (ne : p.pos h (t+1) ≠ Sibling w t) (o : Bool)
    (e : Pair (p.pos h (t+1)) (step (Sibling w t) (if o then !(w.dir t) else w.dir t))) :
    p.pos h (t+1) = pairSite (w.site (t+1)) (w.dir t) o := by
  have f := alternativePair p w ne e
  have l := (p.pos h (t+1)).isLt
  apply Fin.ext
  rw [w.follows]
  cases o <;> cases k : w.dir t <;> simp [Sibling,k,step,Geometry.same,pairSite] at f ⊢ <;> omega

theorem pairAssignments {H : Type} {p : Tapes H} {w : Path} {t : ℕ}
    {u : H → ℕ → ℕ} {v : ℕ → ℕ} (fail : ¬ Direct p w u v t) (ok : Immediate p w t) :
    ∃ f : Bool → H, Function.Injective f ∧
      ∀ o, p.pos (f o) (t+1) = pairSite (w.site (t+1)) (w.dir t) o := by
  obtain ⟨i,j,n,_,_,a,b⟩ := immediateLabels p w fail ok
  refine ⟨fun o => if o then j else i,?_,?_⟩
  · intro x y;cases x <;> cases y <;> simp [n,Ne.symm n]
  intro o
  apply prescribedSite (fun h => fail (Or.inl ⟨_,h⟩))
  cases o
  · exact a
  · exact b

def innerEvent (change choose : Bool) : Event :=
  if change then (if choose then .enter else .silent)
  else (if choose then .visit else .send)

theorem outerSilent (y : Site) (d b c : Bool) :
    emit (pairSite y d true) b y c = .silent := by
  have n : pairSite y d true ≠ y := by
    intro e;have h := congrArg Fin.val e;have := y.isLt
    cases d <;> simp [pairSite] at h <;> omega
  have h (x z : Bool) : step (pairSite y d true) x ≠ step y z := by
    intro j
    have k := aliasNeeded n j
    cases d <;> simp [AliasSite,pairSite,Geometry.same] at k <;> omega
  simp [emit,n,h]

theorem innerChoice (y : Site) (d b c : Bool) :
    emit (pairSite y d false) b y c = innerEvent (d != c) (b == d) := by
  have n : pairSite y d false ≠ y := by
    intro e;have h := congrArg Fin.val e;have := y.isLt
    cases d <;> simp [pairSite] at h <;> omega
  have h (x z : Bool) : step (pairSite y d false) x = step y z ↔ x=d ∧ z=(!d) := by
    constructor
    · intro e;obtain ⟨u,v⟩ := requiredSource n e
      cases d <;> cases z <;> simp [source,pairSite,Fin.ext_iff] at u v ⊢ <;> omega
    · rintro ⟨rfl,rfl⟩;apply Fin.ext
      cases x <;> simp [pairSite,step] <;> omega
  cases d <;> cases b <;> cases c <;> simp [emit,n,h,innerEvent]

#print axioms innerChoice
#print axioms pairAssignments
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open FitsCert Finset OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable {K A : Type} [Fintype A] (keys : ProbComp K) (bad : K → Finset A)
def Joint (d k : ℕ) : Prop :=
  ∀ s : Finset A, s.card = k → Pr[fun x => s ⊆ bad x | keys] * (d:ℝ≥0∞)^k ≤ 1

theorem sumEv [DecidableEq A] (s : Finset A) (f : A → K → ℝ≥0∞) :
    expectedValue keys (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, expectedValue keys (f a) := by
  letI : DecidableEq A := Classical.typeDecidableEq A
  induction s using Finset.induction_on with
  | empty => simp [ev_const]
  | @insert a s ha ih => simp only [sum_insert ha, expectedValue_add, ih]

theorem tail {m k d b : ℕ} (joint : Joint keys bad d k)
    (km : k ≤ m) (hd : 0 < d)
    (num : (Fintype.card A).descFactorial k * 2^b ≤ m.descFactorial k * d^k) :
    Pr[fun x => m ≤ (bad x).card | keys] * 2^b ≤ 1 := by
  let S := (univ : Finset A).powersetCard k
  have h (x : K) : ind (m ≤ (bad x).card) * (m.choose k : ℝ≥0∞) ≤
      ∑ s ∈ S, ind (s ⊆ bad x) := by
    by_cases hx : m ≤ (bad x).card
    · rw [ind_of hx,one_mul]
      calc
        _ ≤ ((bad x).card.choose k : ℝ≥0∞) := by exact_mod_cast Nat.choose_le_choose k hx
        _ = ∑ s ∈ (bad x).powersetCard k, ind (s ⊆ bad x) := by
          rw [sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun s hs => ind_of (mem_powersetCard.mp hs).1)]
          simp
        _ ≤ _ := sum_le_sum_of_subset (fun s hs =>
          mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩)
    · rw [ind_of_not hx,zero_mul]; exact bot_le
  have e := expectedValue_mono_of_support (mx:=keys) (fun x _ => h x)
  rw [expectedValue_mul_const,sumEv keys S (fun s x => ind (s ⊆ bad x))] at e
  have bound : (∑ s ∈ S, expectedValue keys (fun x => ind (s ⊆ bad x))) * (d:ℝ≥0∞)^k ≤
      ((Fintype.card A).choose k : ℝ≥0∞) := by
    rw [sum_mul]
    refine le_trans (b:=∑ _s ∈ S, (1:ℝ≥0∞)) (sum_le_sum ?_) (by simp [S])
    intro s hs
    have a := joint s (mem_powersetCard.mp hs).2
    rw [probEvent_eq_ev_ind] at a
    exact a
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc,mul_assoc] at num
  have n := Nat.le_of_mul_le_mul_left num (Nat.factorial_pos k)
  have nn : ((Fintype.card A).choose k : ℝ≥0∞) * 2^b ≤ (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k := by
    exact_mod_cast n
  rw [probEvent_eq_ev_ind]
  have pos : 0 < m.choose k := Nat.choose_pos km
  apply (ENNReal.mul_le_mul_iff_left (show (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k ≠ 0 by positivity)
    (by finiteness)).mp
  rw [one_mul]
  refine le_trans ?_ nn
  rw [show ∀ a b c d : ℝ≥0∞, a*b*(c*d) = a*c*d*b by intros; ac_rfl]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e (bot_le)).trans bound) (bot_le)
#print axioms tail
end
end Short2755.Primary.RootGame.CellChoice.Build.KeyTail
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def Demand (a w : Path) (t : ℕ) : Prop :=
  Used (unitTape a) w t () ∨
  ∃ k o, t = k+1 ∧ a.site t = pairSite (w.site t) (w.dir k) o

variable {a w : Path} {s t n : ℕ}

theorem demandFar (e : Demand a w t) : Far (unitTape a) w t () := by
  rcases e with h|⟨_,_,_,h⟩
  · exact usedFar _ _ h
  · exact siteFar h

/-- Last direction precludes the two outer positions at absolute distance 1023
when the previous gap has absolute value at most 511. -/
theorem noDemand (e : Close (unitTape a) w t () 511) : ¬ Demand a w (t+1) := by
  rintro (h|⟨k,o,q,h⟩)
  · obtain ⟨z,l,u,v⟩ := closeStep _ _ e
    exact aliasSeparated (usedAlias _ _ h) v (by omega) (by omega)
  have m : k=t := by omega
  subst k
  obtain ⟨z,l,u,v⟩ := e
  have d := gapStep _ _ v
  change Geometry.same (2*z+(a.dir t).toNat-(w.dir t).toNat)
      ((a.site (t+1)).val - (w.site (t+1)).val : ℤ) at d
  rw [h] at d
  have u' := bitNat (a.dir t)
  unfold bit at u'
  let x : ℤ := 2*z+(a.dir t).toNat-(w.dir t).toNat
  have v' := bitNat (w.dir t)
  unfold bit at v'
  have m : -1023 ≤ x ∧ x ≤ 1023 := by unfold x;omega
  have n : x%2049 = if 0≤x then x else x+2049 := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [show x%2049 = (x+2049)%2049 by omega,Int.emod_eq_of_lt (by omega) (by omega)]
  unfold Geometry.same at d
  rw [n] at d
  unfold x at d
  cases o <;> cases k : w.dir t <;> simp [pairSite,k] at d <;> split_ifs at d <;> omega

theorem demandReachable {u : ℕ} (ha : (a.site 0).val < u)
    (hw : (w.site 0).val < u) (e : Demand a w t) : 1024 < u*2^t := by
  by_contra! m
  cases t with
  | zero =>
    rcases e with h|⟨k,_,m,_⟩
    · exact False.elim ((not_lt.mpr m) (reachable _ _ (h:=()) ha hw h))
    · omega
  | succ t =>
    rw [pow_succ,←mul_assoc] at m
    have x := pathWidth a ha t
    have y := pathWidth w hw t
    exact noDemand ⟨((a.site t).val - (w.site t).val : ℤ),by omega,by omega,rfl⟩ e

/-- Allow a silent inner to leave in either direction and an outer at any
nonzero distance up to four. -/
def Released (a w : Path) (s bound : ℕ) : Prop :=
  ∃ d : ℤ, Geometry.same d ((a.site s).val-(w.site s).val : ℤ) ∧ d≠0 ∧
    -(bound:ℤ) ≤ d ∧ d ≤ bound

theorem ageDemand {bound : ℕ} (r : Released a w s bound)
    (h : Demand a w (s+n)) :
    (8 ≤ n ∨ 4 < bound) := by
  by_contra! l
  obtain ⟨d,k,dne,lo,hi⟩ := r
  have z := physicalGap (unitTape a) w s n () k
  obtain ⟨y,f,g,j,_⟩ := gapBound (m:=4) z (by omega) (by omega)
  have u := size_mono (show n ≤ 7 by omega)
  change _ ≤ 128 at u
  exact closeNotFar _ _ ⟨y,by omega,by omega,f⟩ (show (1022:ℤ) ≤ 1022 by decide) (demandFar h)

theorem ageNarrow {bound : ℕ} (r : Released a w s bound) (hb : bound ≤ 2)
    (h : Demand a w (s+n)) :
    9 ≤ n ∧ (bound ≤ 1 → 10 ≤ n) := by
  obtain ⟨d,k,dne,lo,hi⟩ := r
  constructor
  · by_contra! l
    have z := physicalGap (unitTape a) w s n () k
    obtain ⟨y,f,g,j,_⟩ := gapBound (m:=2) z (by omega) (by omega)
    have u := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at u
    exact closeNotFar _ _ ⟨y,by omega,by omega,f⟩ (show (1022:ℤ) ≤ 1022 by decide) (demandFar h)
  intro q
  by_contra! l
  have v := ageDemand (a:=a) (w:=w) (s:=s) (bound:=bound) ⟨d,k,dne,lo,hi⟩ h
  have z := physicalGap (unitTape a) w s (n-1) () k
  obtain ⟨y,f,g,j,_⟩ := gapBound (m:=1) z (by omega) (by omega)
  have u := size_mono (show n-1 ≤ 8 by omega)
  change _ ≤ 256 at u
  rw [show s+n=s+(n-1)+1 by omega] at h
  exact noDemand ⟨y,by omega,by omega,f⟩ h

#print axioms ageNarrow
#print axioms noDemand
#print axioms demandReachable
#print axioms ageDemand
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def innerRuns (i : ℕ) (flip : Bool) : List Run :=
  if flip then .dark :: (List.range (4-i)).map (fun j => .joins i (i+1+j))
  else [.visit i,.send i]

def forcedRuns (i : ℕ) (outer flip : Bool) : List Run :=
  if outer then [.dark] else innerRuns i flip

variable {a w : Path} {s i : ℕ} {outer d : Bool}
theorem pairNoRoot (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) :
    (slot a w s 0).central = false := by
  apply Bool.eq_false_iff.mpr
  intro z
  have c := (sameCenter a w s 0).mp z
  rw [Nat.add_zero] at c
  exact noActivationFromCenter (unitTape a) w (h:=()) (t:=s) c i (by omega) (siteFar e)

theorem pairOnly (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer)
    (j : ℕ) (hj : j < 4) (k : (slot a w s j).arrival=true) : j=i := by
  have u := usedFar _ _ ((arrivalEq ..).mp k)
  have v := siteFar e
  have := separated _ _ u v
  have := separated _ _ v u
  omega

theorem prescribedRun (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) {r : Run}
    (h : Models a w s r) :
    r ∈ forcedRuns i outer (d != w.dir (s+i)) := by
  have g := pairNoRoot hi e
  rw [h.2 0 (by decide)] at g
  have m := h.2 i hi
  rw [slot,event,e] at m
  by_cases z : r = .dark
  · subst r
    cases outer
    · rw [innerChoice] at m
      unfold forcedRuns innerRuns
      simp only [Bool.false_eq_true, if_false]
      split
      · simp
      · rename_i j
        simp [innerEvent,j,Run.atSlot] at m
        split at m <;> contradiction
    · simp [forcedRuns]
  have t : r.toll=1 := by
    cases r <;> simp [Run.toll,Run.atSlot,Event.central] at g z ⊢
    split_ifs at g <;> simp [Event.central] at g <;> omega
  have u := Run.span h.1 z
  have a' := Run.arriving h.1 t
  have j := pairOnly hi e r.first (by omega) (by rw [h.2 _ (by omega)];exact a')
  rw [j] at a'
  cases outer
  · rw [innerChoice] at m
    have v := h.1
    cases r <;> simp only [Run.toll,Run.first,Run.valid] at t j v <;> try contradiction
    all_goals subst i; simp [forcedRuns,innerRuns,innerEvent,Run.atSlot] at m ⊢
    all_goals split_ifs at m ⊢ <;> try contradiction
    all_goals simp <;> try omega
    rename_i x y _ _
    exact ⟨y-(x+1),by omega,by omega⟩
  · rw [outerSilent] at m
    rw [←m] at a'
    contradiction

theorem pairRun (hi : i < 4)
    (e : a.site (s+i) = pairSite (w.site (s+i)) d outer) :
    ∃ r ∈ forcedRuns i outer (d != w.dir (s+i)), Models a w s r := by
  obtain ⟨r,h⟩ := classify a w s
  exact ⟨r,prescribedRun hi e h,h⟩

#print axioms pairRun
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open FitsCert Finset OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000


structure Failures where
  leaf : Finset P
  branch : Finset Branch
  suffix : Finset Tail
  top : Finset (Fin 412)

variable {K : Type} (keys : ProbComp K) (a : K → Failures)
def strong (x : Failures) := x.leaf.card ≤ 614407 ∧ x.branch.card ≤ 82 ∧
  x.suffix.card ≤ 2 ∧ x.top.card ≤ 0
def usable (x : Failures) := x.leaf.card ≤ 614407 ∧ x.branch.card ≤ 145 ∧
  x.suffix.card ≤ 12 ∧ x.top.card ≤ 5

def eps (b : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/2^b:ℚ):ℝ)
theorem convertTail {p : ℝ≥0∞} {b : ℕ} (h : p * 2^b ≤ 1) : p ≤ eps b := by
  unfold eps
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inr (by finiteness))).mpr h

theorem either (p q : K → Prop) :
    Pr[fun x => ¬(p x ∧ q x) | keys] ≤ Pr[fun x => ¬p x | keys] + Pr[fun x => ¬q x | keys] := by
  rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,probEvent_eq_ev_ind,←expectedValue_add]
  apply expectedValue_mono_of_support
  intro x _
  by_cases hp : p x
  · by_cases h : q x <;> simp [hp,h,ind]
  · by_cases h : q x <;> simp [hp,h,ind]

structure Laws : Prop where
  h0 : Joint keys (fun x => (a x).leaf) (2^19-1) 110
  h1 : Joint keys (fun x => (a x).branch) (2^23-1) 58
  h2 : Joint keys (fun x => (a x).suffix) (2^28-1) 3
  h3 : Joint keys (fun x => (a x).top) (2^34-1) 1
  h4 : Joint keys (fun x => (a x).branch) (2^23-1) 121
  h5 : Joint keys (fun x => (a x).suffix) (2^28-1) 13
  h6 : Joint keys (fun x => (a x).top) (2^34-1) 6

theorem strongMass (law : Laws keys a) :
    Pr[fun x => ¬strong (a x) | keys] ≤ eps 24 := by
  unfold strong
  have t0 : Pr[fun x => ¬(a x).leaf.card ≤ 614407 | keys] ≤ eps 170 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=614408) law.h0 (by decide) (by decide) (by simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t1 : Pr[fun x => ¬(a x).branch.card ≤ 82 | keys] ≤ eps 60 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=83) law.h1 (by decide) (by decide) (by simp only [Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t2 : Pr[fun x => ¬(a x).suffix.card ≤ 2 | keys] ≤ eps 33 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=3) law.h2 (by decide) (by decide) (by simp only [Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t3 : Pr[fun x => ¬(a x).top.card ≤ 0 | keys] ≤ eps 25 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=1) law.h3 (by decide) (by decide) (by simp only [Fintype.card_fin]; decide +kernel))
  refine (either keys _ _).trans ((add_le_add t0 ((either keys _ _).trans
    (add_le_add t1 ((either keys _ _).trans (add_le_add t2 t3))))).trans ?_)
  unfold eps
  push_cast
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
#print axioms strongMass

theorem usableMass (law : Laws keys a) :
    Pr[fun x => ¬usable (a x) | keys] ≤ eps 160 := by
  unfold usable
  have t0 : Pr[fun x => ¬(a x).leaf.card ≤ 614407 | keys] ≤ eps 170 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=614408) law.h0 (by decide) (by decide) (by simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t4 : Pr[fun x => ¬(a x).branch.card ≤ 145 | keys] ≤ eps 185 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=146) law.h4 (by decide) (by decide) (by simp only [Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t5 : Pr[fun x => ¬(a x).suffix.card ≤ 12 | keys] ≤ eps 166 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=13) law.h5 (by decide) (by decide) (by simp only [Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t6 : Pr[fun x => ¬(a x).top.card ≤ 5 | keys] ≤ eps 161 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertTail (tail keys _ (m:=6) law.h6 (by decide) (by decide) (by simp only [Fintype.card_fin]; decide +kernel))
  refine (either keys _ _).trans ((add_le_add t0 ((either keys _ _).trans
    (add_le_add t4 ((either keys _ _).trans (add_le_add t5 t6))))).trans ?_)
  unfold eps
  push_cast
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
#print axioms usableMass
end
end Short2755.Primary.RootGame.CellChoice.Build.KeyTail
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

variable {a w : Path} {s t n : ℕ}

theorem leftSize {e : Event} (h : event a w t=e) (r : e.out=true) :
    Released a w (t+1) (if e.extra then 2 else 1) := by
  subst e
  obtain ⟨z,k,u,l,j,m⟩ := releaseSize _ _ (leave a w t r)
  refine ⟨z,k,u,?_⟩
  split
  · exact ⟨l,j⟩
  · rename_i n
    exact m (Bool.eq_false_iff.mpr n)

theorem quietSize {o d : Bool} (h : a.site t = pairSite (w.site t) d o)
    (dark : event a w t=.silent) :
    Released a w (t+1) (if o then 4 else 1) := by
  have z := gapStep (unitTape a) w (t:=t) (h:=())
    (z:=if o then (if d then 1023 else 1026) else (if d then 1024 else 1025))
    (by change Geometry.same _ ((a.site t).val-(w.site t).val : ℤ)
        rw [h]
        cases o <;> cases d <;> simp [Geometry.same,pairSite] <;> omega)
  simp only [unitTape] at z
  refine ⟨(if d then -1 else 1)*(if o then 3 else 1)+(a.dir t).toNat-(w.dir t).toNat,?_,?_⟩
  · unfold Geometry.same at z ⊢
    cases o <;> cases d <;> simp at z ⊢ <;> omega
  cases o
  · rw [event,h,innerChoice] at dark
    cases b : a.dir t <;> cases c : w.dir t <;> cases d <;> simp [innerEvent,b,c] at dark ⊢
  · cases a.dir t <;> cases w.dir t <;> cases d <;> decide

theorem ageOuterGuard {bound : ℕ} (r : Released a w s bound)
    (h : Support ((a.site (s+n)).val-(w.site (s+n)).val : ℤ)) :
    (bound ≤ 4 → 7 ≤ n) ∧ (bound ≤ 2 → 8 ≤ n) ∧ (bound ≤ 1 → 9 ≤ n) := by
  obtain ⟨d,k,u,lo,hi⟩ := r
  have z := physicalGap (unitTape a) w s n () k
  refine ⟨?_,?_,?_⟩
  all_goals
    intro q
    by_contra! l
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=4) z (by omega) (by omega)
    have v := size_mono (show n ≤ 6 by omega)
    change _ ≤ 64 at v
    have := supportSeparated h f (by omega) (by omega)
    omega
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=2) z (by omega) (by omega)
    have v := size_mono (show n ≤ 7 by omega)
    change _ ≤ 128 at v
    have := supportSeparated h f (by omega) (by omega)
    omega
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=1) z (by omega) (by omega)
    have v := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at v
    have := supportSeparated h f (by omega) (by omega)
    omega

#print axioms leftSize
#print axioms quietSize
#print axioms ageOuterGuard
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
def ratio : ℚ := Z / (Second.Zw : ℚ)
theorem ratioOne : 1 ≤ ratio := by decide +kernel

theorem unit (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {p : ℚ} (hp : 0 ≤ p)
    (hu : p ≤ 1) (n i : ℕ) : 0 ≤ single p f n i ∧ single p f n i ≤ 1 := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih =>
    rw [single]
    have a := sub_nonneg.mpr hu
    exact ⟨add_nonneg (mul_nonneg a (ih i).1) (mul_nonneg hp (ih _).1),
      (add_le_add (mul_le_mul_of_nonneg_left (ih i).2 a)
        (mul_le_mul_of_nonneg_left (ih _).2 hp)).trans_eq (by ring)⟩

-- Spend one likelihood factor on each hit, and charge the d-th hit in full.
theorem changeRate (f : ℕ → ℚ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {p t : ℚ} (ht : 0 ≤ t) (le : t ≤ p) (hu : p ≤ 1) (bound : p ≤ ratio*t)
    (n i d : ℕ) :
    single p f n i ≤ ratio^(d-1) * single t f n i + n.choose d * p^d := by
  have r := ratioOne
  have rp : 0 ≤ ratio := le_trans zero_le_one r
  have hp := ht.trans le
  have ht' := le.trans hu
  induction n generalizing i d with
  | zero =>
    have u := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d-1) r) (hf i).1
    rw [one_mul] at u
    exact u.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    cases d with
    | zero =>
      have a := (unit f hf ht ht' (n+1) i).1
      simpa using (unit f hf hp hu (n+1) i).2.trans (le_add_of_nonneg_left a)
    | succ d =>
      rw [single,single,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_one]
      have x := mul_le_mul_of_nonneg_left (ih i (d+1)) (sub_nonneg.mpr hu)
      rw [Nat.succ_sub_one,mul_add] at x
      have a := (unit f hf ht ht' n i).1
      have b := (unit f hf ht ht' n (i+1)).1
      have x1 := mul_le_mul_of_nonneg_right (sub_le_sub_left le 1)
        (mul_nonneg (pow_nonneg rp d) a)
      have x2 := mul_le_of_le_one_left (show 0 ≤ (n.choose (d+1):ℚ)*p^(d+1) by positivity)
        (sub_le_self 1 hp)
      have y : p * single p f n (i+1) ≤ ratio^d * (t * single t f n (i+1)) +
          n.choose d * p^(d+1) := by
        cases d with
        | zero =>
          simp only [pow_zero,Nat.zero_add,pow_one,Nat.choose_zero_right,Nat.cast_one,one_mul]
          exact (mul_le_of_le_one_right hp (unit f hf hp hu n (i+1)).2).trans
            (le_add_of_nonneg_left (mul_nonneg ht b))
        | succ d =>
          have y := mul_le_mul_of_nonneg_left (ih (i+1) (d+1)) hp
          rw [Nat.succ_sub_one,mul_add] at y
          have z := mul_le_mul_of_nonneg_right bound (mul_nonneg (pow_nonneg rp d) b)
          rw [pow_succ ratio, pow_succ p (d+1)]
          linarith only [y,z]
      linarith only [x,x1,x2,y]

def tail : ℚ := ((2^40+71761947897:ℚ) * (36/Second.Zw))^94 / (Nat.factorial 94:ℚ)
theorem tailBound {n : ℕ} (hn : n ≤ 2^40+71761947897) {p : ℚ}
    (hp : 0 ≤ p) (pu : p ≤ 36/Second.Zw) :
    (n.choose 94 : ℚ)*p^94 ≤ tail := by
  have h : (n.choose 94 : ℚ) ≤ (n:ℚ)^94 / (Nat.factorial 94:ℚ) := Nat.choose_le_pow_div 94 n
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hp _)).trans
  rw [div_mul_eq_mul_div,←mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast hn) pu hp (by positivity)) _
#print axioms changeRate
#print axioms tailBound
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

namespace Paired

def Available (radius i : ℕ) (mark : Bool) :=
  (radius=1 ∨ radius=2 ∨ radius=4) ∧ (radius=4 → i=0 → mark=true)
def prepaid (radius : ℕ) (mark : Bool) := if mark then 1 else radius
def premium (radius : ℕ) (mark : Bool) := if mark then radius else 1

/-- In units of 1/4096. Age counts whole words since the word of departure. -/
def enter (age slot tag : ℕ) : ℕ :=
  if age ≤ 1 then 0
  else if age = 2 then (if slot < 2 ∧ tag ≠ 4 then 0 else 2*tag)
  else if age = 3 then (if slot < 2 then 2*tag else 2)
  else 1

/-- In units of 1/2048. -/
def guard (age tag : ℕ) : ℕ :=
  if age ≤ 1 then 0
  else if age = 2 then (if tag = 4 then 16 else 0)
  else if age = 3 then (if tag=1 then 4 else 8)
  else 1

theorem byAge {n charge : ℕ} (l : 8≤n)
    (a : n<9 → 8≤charge) (b : n<10 → 4≤charge)
    (c : n<11 → 2≤charge) (d : 1≤charge) :
    ceiling (2^n) * 2048 ≤ charge * 2^n := by
  by_cases k : 11 ≤ n
  · exact (ceilingPower k (by decide)).trans ((one_mul (2^n)).symm.le.trans (Nat.mul_le_mul_right _ d))
  by_cases j : 10 ≤ n
  · apply le_trans _ (Nat.mul_le_mul_right _ (c (by omega)))
    have := ceilingPower j (by decide)
    norm_num at this
    omega
  by_cases m : 9 ≤ n
  · apply le_trans _ (Nat.mul_le_mul_right _ (b (by omega)))
    have := ceilingPower m (by decide)
    norm_num at this
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ (a (by omega)))
  have := ceilingPower l (by decide)
  norm_num at this
  omega

variable {a w : Path} {s n i j age r : ℕ} {mark : Bool}

theorem demandPrice (h : Released a w s r) (back : Demand a w (s+n))
    (ok : Available r i mark) (hi : i < 4) (hj : j < 4) (eq : 1+i+n=4*age+j) :
    ceiling (2^n) * 4096 ≤ prepaid r mark * enter age j (premium r mark) * (2*2^n) := by
  obtain ⟨u,g⟩ := ok
  have l := ageDemand h back
  have v := ageNarrow (n:=n) h
  have b : 8 ≤ n := by omega
  suffices k : ceiling (2^n) * 2048 ≤ prepaid r mark * enter age j (premium r mark) * 2^n by
    rw [←Nat.mul_assoc,Nat.mul_right_comm _ 2]
    omega
  have e : 2 ≤ age := by omega
  rw [enter,if_neg (by omega)]
  have early : age = 2 → j < 2 → premium r mark = 4 := by
    intro y z
    have rr : r = 4 := by
      by_contra f
      have d := v (by omega) back
      omega
    have m := g rr (by omega)
    simp [premium,rr,m]
  by_cases y : age=2
  · rw [if_pos y,if_neg (show ¬(j<2 ∧ premium r mark ≠ 4) from fun q => q.2 (early y q.1))]
    rcases u with rfl|rfl|rfl
    all_goals try have d := v (by decide) back
    all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] <;> apply byAge b <;> omega
  rw [if_neg y]
  rcases u with rfl|rfl|rfl
  all_goals try have d := v (by decide) back
  all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] at *
  all_goals split_ifs <;> apply byAge b <;> omega

theorem guardPrice (h : Released a w s r)
    (back : Support ((a.site (s+n)).val-(w.site (s+n)).val : ℤ))
    (ok : Available r i mark) (hi : i < 4) (eq : 1+i+n=4*age) :
    ceiling (2^n) * 2048 ≤ prepaid r mark * guard age (premium r mark) * 2^n := by
  obtain ⟨u,g⟩ := ok
  obtain ⟨l,k,m⟩ := ageOuterGuard h back
  have e : 2 ≤ age := by omega
  rw [guard,if_neg (by omega)]
  by_cases b : 8 ≤ n
  · rcases u with rfl|rfl|rfl
    all_goals cases mark <;> simp only [prepaid,premium,Bool.false_eq_true,if_false,if_true] at *
    all_goals split_ifs <;> apply byAge b <;> omega
  have t : r=4 := by omega
  have x := g t (by omega)
  rw [t,x,if_pos (show age=2 by omega)]
  have u := ceilingPower (show 7 ≤ n by omega) (by decide)
  norm_num [prepaid,premium] at u ⊢
  omega

#print axioms guardPrice
#print axioms demandPrice
end Paired
end Short2755.Primary.RootGame.Alias29.Reentry
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

variable (a : Failures)
def branchCut : Finset P := univ ×ˢ a.branch
def suffixCut : Finset P := univ ×ˢ (univ ×ˢ a.suffix)
def topCut : Finset P := univ ×ˢ (univ ×ˢ (univ ×ˢ a.top))
def surviving : Finset P := univ \ (a.leaf ∪ branchCut a ∪ suffixCut a ∪ topCut a)
def mass := bill copies (surviving a)
theorem lower (h : usable a) : Second.Zw ≤ mass a ∧ mass a ≤ Z := by
  have z (s : Finset P) : bill copies s ≤ s.card*36 := by
    exact (sum_le_card_nsmul _ _ 36 (fun p _ => show copies (cls p) ≤ 36 from
      (by decide +kernel : ∀ t, copies t ≤ 36) _)).trans_eq (by rw [smul_eq_mul])
  have u := (z a.leaf).trans (Nat.mul_le_mul_right 36 h.1)
  have v : bill copies (branchCut a) ≤ 512*145*36 := by
    refine (z _).trans (Nat.mul_le_mul_right 36 ?_)
    simpa [branchCut] using Nat.mul_le_mul_left 512 h.2.1
  have w (S : Finset Tail) : bill copies (univ ×ˢ (univ ×ˢ S)) ≤ 512*(Z1*6)*S.card := by
    unfold FitsCert.bill cls
    rw [sum_product]
    simp only [sum_product,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [sum_comm]
    have bound := sum_le_card_nsmul S (fun t => ∑ b : Fin 992, copies (kind b t.2)) (Z1*6)
      (fun t _ => by rw [fan]; split <;> decide +kernel)
    rw [smul_eq_mul] at bound
    exact (Nat.mul_le_mul_left 512 bound).trans_eq (by ring)
  have s : bill copies (suffixCut a) ≤ 512*(Z1*6)*12 :=
    (w a.suffix).trans (Nat.mul_le_mul_left _ h.2.2.1)
  have t : bill copies (topCut a) ≤ 512*(Z1*6)*(512*5) := by
    apply (w (univ ×ˢ a.top)).trans
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.2.2.2)
  have both := (FitsCert.union copies (a.leaf ∪ branchCut a) (suffixCut a)).trans
    (Nat.add_le_add ((FitsCert.union copies a.leaf (branchCut a)).trans (Nat.add_le_add u v)) s)
  have all := (FitsCert.union copies (a.leaf ∪ branchCut a ∪ suffixCut a) (topCut a)).trans
    (Nat.add_le_add both t)
  have b := (sum_sdiff (f:=fun p => copies (cls p))
      (subset_univ (a.leaf ∪ branchCut a ∪ suffixCut a ∪ topCut a))).symm.le.trans
    (Nat.add_le_add_left all _)
  change bill copies univ ≤ mass a + _ at b
  rw [massFull] at b
  have eq : Z = Second.Zw + (614407*36 + 512*145*36 + 512*(Z1*6)*12 + 512*(Z1*6)*(512*5)) :=
    by decide +kernel
  constructor
  · omega
  · rw [←massFull]
    exact sum_le_sum_of_subset (subset_univ _)

def clean : Bad := ⟨∅,∅,∅,by decide,by decide,by decide⟩
theorem cleanLive : live clean = univ := by simp [live,clean,firstCut,secondCut]
theorem cleanWt (j : P) : (draw clean).wt j = rate Z (cls j) := by
  have e : weight clean = Z := by rw [weight,cleanLive,massFull]
  exact (if_pos (by rw [cleanLive]; exact mem_univ j : j ∈ live clean)).trans (congrArg (fun w : ℕ => rate w (cls j)) e)

def masked (h : usable a) : Law P where
  wt p := if p ∈ surviving a then rate (mass a) (cls p) else 0
  pos p := by unfold rate; split <;> positivity
  unit := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    unfold rate
    rw [←sum_div,←Nat.cast_sum]
    change (mass a:ℚ) / mass a = 1
    have e : 0 < mass a := lt_of_lt_of_le (by decide +kernel : 0 < Second.Zw) (lower a h).1
    exact div_self (by positivity)
#print axioms lower
#print axioms cleanWt
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

/-- A zero-activity word has three possible treatments. Plain dark incurs
no debit. A mandatory silent inner fixes one outgoing direction. A mandatory
outer instead uses two separate silent choices. -/
inductive Choice where
  | plain (r : Run)
  | muted (i : ℕ) (outer bit : Bool)
deriving DecidableEq, Repr

namespace Choice

def run : Choice → Run
  | plain r => r
  | muted .. => .dark

/-- Counting surrogate only, never used to give a digit credit. -/
def shape : Choice → Run
  | plain r => r
  | muted i .. => .visit i

def radius : Choice → ℕ
  | plain r => if r.wide then 2 else 1
  | muted _ outer _ => if outer then 4 else 1

def Matches (a w : Path) (s : ℕ) (x : Choice) :=
  Models a w s x.run ∧
    match x with
    | plain _ => True
    | muted i outer bit => i < 4 ∧ 0 < s+i ∧
        a.site (s+i) = pairSite (w.site (s+i)) (w.dir (s+i-1)) outer ∧
        a.dir (s+i) = if outer then bit else w.dir (s+i)

def reserved (i : ℕ) (outer flip : Bool) : List Choice :=
  if outer then [muted i true false,muted i true true]
  else (innerRuns i flip).map (fun r => if r=.dark then muted i false false else plain r)

variable {a w : Path} {s i : ℕ} {o : Bool} {x : Choice}

theorem assign (hi : i < 4) (t : 0 < s+i)
    (g : a.site (s+i)=pairSite (w.site (s+i)) (w.dir (s+i-1)) o) :
    ∃ x ∈ reserved i o (w.dir (s+i-1) != w.dir (s+i)), Matches a w s x := by
  obtain ⟨r,u,m⟩ := pairRun hi g
  cases o
  · simp only [reserved,Bool.false_eq_true,if_false]
    refine ⟨_,List.mem_map.mpr ⟨r,u,rfl⟩,?_⟩
    split
    · rename_i j;subst r
      refine ⟨m,hi,t,g,?_⟩
      have e := m.2 i hi
      rw [slot,event,g,innerChoice] at e
      change _ = Event.silent at e
      simp only [Bool.false_eq_true,if_false]
      cases c : w.dir (s+i-1) <;> cases d : w.dir (s+i) <;> cases b : a.dir (s+i) <;>
        simp [b,c,d,innerEvent] at e ⊢
    · exact ⟨m,trivial⟩
  · simp [forcedRuns] at u;subst r
    exact ⟨muted i true (a.dir (s+i)),by cases a.dir (s+i) <;> simp [reserved],m,hi,t,g,rfl⟩

theorem valid (h : Matches a w s x) : x.shape.valid := by
  cases x
  · exact h.1.1
  · exact h.2.1

theorem outset (h : Matches a w s x) :
    (x.shape.atSlot 0).central=(x.run.atSlot 0).central := by
  cases x
  · rfl
  · simp only [shape,run,Run.atSlot]; split <;> rfl

theorem finish (h : Matches a w s x) :
    (x.shape.atSlot 3).live=(x.run.atSlot 3).live := by
  cases x
  · rfl
  · simp only [shape,run,Run.atSlot]; split <;> rfl

#print axioms assign
end Choice
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.CodeW Grid.Join.CoverageSplit
def fee (k : Fin 3) (n : ℕ) := hits (PrefixMean.full k) n []
theorem valid (k : Fin 3) (n : ℕ) : 0 ≤ fee k n ∧ fee k n ≤ 1 := by
  suffices ∀ H, 0 ≤ hits (PrefixMean.full k) n H ∧ hits (PrefixMean.full k) n H ≤ 1 from this []
  induction n with
  | zero =>
    intro H
    refine ⟨PrefixMean.positive _ _, ?_⟩
    rw [hits,PrefixMean.full]
    exact (umean_mono (g:=fun _ => (1:ℚ)) (fun _ => by split <;> norm_num)).trans_eq (umean_const _ _)
  | succ n ih =>
    intro H
    rw [hits]
    exact ⟨umean_nonneg fun x => (ih (x::H)).1,
      (umean_mono fun x => (ih (x::H)).2).trans_eq (umean_const _ _)⟩

variable (a : Failures) (h : usable a)
theorem weights (j : P) (mem : j ∈ surviving a) :
    0 ≤ (draw clean).wt j ∧ (draw clean).wt j ≤ (masked a h).wt j ∧
    (masked a h).wt j ≤ 36/Second.Zw ∧ (masked a h).wt j ≤ ratio*(draw clean).wt j := by
  have lo : (Second.Zw:ℚ) ≤ mass a := by exact_mod_cast (lower a h).1
  have hi : (mass a:ℚ) ≤ Z := by exact_mod_cast (lower a h).2
  have zw : 0 < (Second.Zw:ℚ) := by decide +kernel
  have m := zw.trans_le lo
  have z := m.trans_le hi
  have lim : (slot (cls j):ℚ) ≤ 36 := (by decide +kernel : ∀ t : Fin 3, (slot t:ℚ) ≤ 36) _
  rw [cleanWt,show (masked a h).wt j = rate (mass a) (cls j) from if_pos mem]
  unfold rate
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) m hi,
    (div_le_div_of_nonneg_right lim m.le).trans (div_le_div_of_nonneg_left (by norm_num) zw lo),?_⟩
  refine (div_le_div_of_nonneg_left (by positivity) zw lo).trans_eq ?_
  unfold ratio
  field_simp

def mean (n : ℕ) := (masked a h).ev fun j =>
  single ((masked a h).wt j) (fee (cls j)) n 0

theorem compare (n : ℕ) (hn : n ≤ 2^40+71761947897) :
    mean a h n ≤ ratio^94 * PrefixMean.average clean n + tail := by
  have rp : 0 ≤ ratio := le_trans zero_le_one ratioOne
  have tt : 0 ≤ tail := by unfold tail; positivity
  have e : (∑ j, (masked a h).wt j * tail) = tail := by rw [←sum_mul,(masked a h).unit,one_mul]
  unfold mean PrefixMean.average Law.ev
  conv_rhs => rhs; rw [←e]
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let p := (masked a h).wt j
  let t := (draw clean).wt j
  have nn := PrefixMean.zeroLess ((draw clean).pos j) (show t ≤ 1 by
    unfold t
    rw [cleanWt]
    exact (by decide +kernel : ∀ k : Fin 3, rate Z k ≤ 1) _) (cls j) n
  by_cases mem : j ∈ surviving a
  · obtain ⟨ht,le,pu,b⟩ := weights a h j mem
    have hp := ht.trans le
    have u := pu.trans (by decide +kernel : (36:ℚ)/Second.Zw ≤ 1)
    have main := (changeRate _ (valid (cls j)) ht le u b n 0 94).trans
      (add_le_add le_rfl (tailBound hn hp pu))
    refine (mul_le_mul_of_nonneg_left main hp).trans ?_
    rw [mul_add]
    apply add_le_add _ le_rfl
    apply (mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg rp _) nn)).trans_eq
    change ratio*t*(ratio^93 * single t (fee (cls j)) n 0) =
      ratio^94*(t * single t (fee (cls j)) n 0)
    ring
  · have z : (masked a h).wt j = 0 := if_neg mem
    rw [z,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (pow_nonneg rp _) (mul_nonneg ((draw clean).pos j) nn)
#print axioms compare
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Choice
open Contacts
set_option maxHeartbeats 780000
set_option maxRecDepth 6200

def site (w : Path) (s : ℕ) : Choice → Site
  | plain r => (destination w s r).1
  | muted i o _ => pairSite (w.site (s+i)) (w.dir (s+i-1)) o

variable {a w z : Path} {s i : ℕ} {x : Choice}
theorem need (m : Matches a w s x) (t : x.shape.toll=1) :
    Demand a w (s+x.shape.first) ∧ a.site (s+x.shape.first)=x.site w s := by
  cases x with
  | plain r =>
    have v := contact m.1 t
    exact ⟨Or.inl v.1,v.2⟩
  | muted i o b =>
    have h := m.2
    exact ⟨Or.inr ⟨s+i-1,o,by change s+i=_;omega,h.2.2.1⟩,h.2.2.1⟩

theorem fixed (m : Matches a w s x) (n : Matches z w s x)
    (l : x.shape.first ≤ i) (u : i < x.shape.finalBit) :
    a.dir (s+i)=z.dir (s+i) := by
  cases x with
  | plain r =>
    exact (prescribed m.1 l u).trans (prescribed n.1 l u).symm
  | muted j o b =>
    change j ≤ i at l
    change i < j+1 at u
    rw [show i=j by omega]
    exact m.2.2.2.2.trans n.2.2.2.2.symm

theorem released (m : Matches a w s x) (d : x.shape ≠ .dark)
    (off : (x.shape.atSlot 3).live ≠ true) :
    Released a w (s+x.shape.finalBit) x.radius := by
  cases x with
  | plain r =>
    have z := Run.span (r:=r) m.1.1 d
    obtain ⟨p,g⟩ := (Run.outOrLive (r:=r) m.1.1 d).resolve_left (fun f => off f.1)
    have u := leftSize (e:=r.atSlot (r.finalBit-1)) (m.1.2 _ (show r.finalBit-1 < 4 by omega)) p
    rw [g,show s+(r.finalBit-1)+1=s+r.finalBit by omega] at u
    exact u
  | muted i o b =>
    have q := quietSize m.2.2.2.1 (m.1.2 i m.2.1)
    rw [add_assoc] at q
    exact q

theorem releasedSame (m : Matches a w s x) (n : Matches z w s x)
    (d : x.shape ≠ .dark) (off : (x.shape.atSlot 3).live ≠ true) :
    a.site (s+x.shape.finalBit)=z.site (s+x.shape.finalBit) := by
  cases x with
  | plain r =>
    have y := Run.span (r:=r) m.1.1 d
    obtain ⟨p,_⟩ := (Run.outOrLive (r:=r) m.1.1 d).resolve_left (fun f => off f.1)
    have f := m.1.2 _ (show r.finalBit-1 < 4 by omega)
    have g := n.1.2 _ (show r.finalBit-1 < 4 by omega)
    simp only [slot,run] at f g
    have u := leave a w (s+(r.finalBit-1)) (by rw [f];exact p)
    have v := leave z w (s+(r.finalBit-1)) (by rw [g];exact p)
    rw [f] at u
    rw [g] at v
    have h := sameSite w u v
    rw [show s+(r.finalBit-1)+1=s+r.finalBit by omega] at h
    exact h
  | muted i o b =>
    change a.site (s+(i+1))=z.site (s+(i+1))
    rw [← add_assoc,a.follows,z.follows,m.2.2.2.1,n.2.2.2.1,m.2.2.2.2,n.2.2.2.2]

#print axioms need
#print axioms fixed
#print axioms released
#print axioms releasedSame
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Choice
end
section
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.CodeW Grid.Join.CoverageSplit
open scoped ENNReal
open AllRows
variable (a : Failures) (h : usable a)
def Nmax : ℕ := 2^40+71761947897
theorem monotoneMean : Monotone (mean a h) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold mean Law.ev
  apply sum_le_sum
  intro j _
  have hp := (masked a h).pos j
  have up : (masked a h).wt j ≤ 1 := by
    by_cases mem : j ∈ surviving a
    · exact (weights a h j mem).2.2.1.trans (by decide +kernel)
    · rw [show (masked a h).wt j = 0 from if_neg mem]; norm_num
  apply mul_le_mul_of_nonneg_left _ hp
  have m := PrefixMean.rises hp up (PrefixMean.increasing (cls j)) n 0
  dsimp only
  rw [single]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left m hp]

theorem unmasked {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u) (test : PrefixMean.endpoints v u)
    (hm : envelope (fun _ => 0) ≤ 1) :
    PrefixMean.average clean Nmax ≤ 1/2/scale := by
  have hw : tightO ∈ tightTable := by simp [tightTable]
  have m := (le_add_of_nonneg_right (by norm_num : (0:ℚ) ≤ 0)).trans
    (means (fun _ => 0) hm tightO hw)
  exact PrefixMean.completeEndpoints oneKey (fun _ => clean) tightO hw m hv hu test ()

def cap := ratio^94 * (1/2/scale) + tail
theorem price {n : ℕ} (hn : n ≤ Nmax) (base : PrefixMean.average clean Nmax ≤ 1/2/scale) :
    mean a h n ≤ cap :=
  ((monotoneMean a h hn).trans (compare a h Nmax le_rfl)).trans
    (add_le_add (mul_le_mul_of_nonneg_left base (by exact pow_nonneg (zero_le_one.trans ratioOne) _)) le_rfl)

theorem numeric : Alt131.c + Alt131.acc * cap ≤ 28637/10000/2^127 := by decide +kernel

theorem room (q : ℕ) : (q:ℚ) * (495/100/2^127) ≤ 5 * allowanceAt q := by
  have h : (q:ℚ)*(99/100/2^127) ≤ allowanceAt q := by
    unfold allowanceAt
    split
    next h => exact (Prefix.ceilingIff q _).mpr (loadShort q h)
    next => exact le_rfl
  linarith only [h]

theorem linear {n : ℕ} (hn : n ≤ Nmax) (base : PrefixMean.average clean Nmax ≤ 1/2/scale)
    (q : ℕ) :
    q * (Alt131.c + Alt131.acc * mean a h n) + q*(20863/10000/2^127) ≤ 5 * allowanceAt q := by
  have t := (add_le_add (le_refl Alt131.c) (mul_le_mul_of_nonneg_left (price a h hn base)
    (by decide +kernel : 0 ≤ Alt131.acc))).trans numeric
  linarith only [room q,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg q)]

theorem tape {I : Type} [Fintype I] (t : Tape I) (q n : ℕ) (hn : n ≤ Nmax)
    (base : PrefixMean.average clean Nmax ≤ 1/2/scale)
    (mx : t.ev t.mx ≤ Alt131.c + Alt131.acc * mean a h n)
    (p : ℝ≥0∞) (hp : p ≤ ENNReal.ofReal ((t.cost q + q*(20863/10000/2^127):ℚ):ℝ)) :
    p ≤ ENNReal.ofReal ((5*allowanceAt q:ℚ):ℝ) := by
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  apply (Rat.cast_le (K:=ℝ)).mpr
  exact (add_le_add ((t.weak q).trans (mul_le_mul_of_nonneg_left mx (Nat.cast_nonneg q))) le_rfl).trans
    (linear a h hn base q)
#print axioms unmasked
#print axioms tape
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600
variable {X K : Type} (p : X → Path)
theorem sparseStep {key : X → K} {S T : Finset X} {d n s : ℕ} {M : ℚ}
    {r : Choice} {w : Path} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S)
    (models : ∀ x ∈ T, Choice.Matches (p x) w s r)
    (span : r.shape.first ≤ r.shape.finalBit) (time : d+n=s+r.shape.first) (last : s+r.shape.finalBit ≤ 44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d n = read (p y) d n) :
    Sparse p blank T (s+r.shape.finalBit) (F.card*M/2^(s+r.shape.finalBit-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,
    show 44-(s+r.shape.finalBit)+(s+r.shape.finalBit-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have hx' := u (v hx)
  have hy' := u (v hy)
  have a := agreement x hx' y hy' (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < d+n
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin n)
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  by_cases tail : s+r.shape.finalBit ≤ i
  · exact (e x (v hx) y (v hy)).2 i tail hi
  have q := Choice.fixed (models x hx') (models y hy') (i:=i-s) (by omega) (by omega)
  rw [show s+(i-s)=i by omega] at q
  exact q

theorem priceOrigin {a w : Path} {b : Fin 11} {j : Fin 4}
    {u : ℕ} (hu : Width u) (ha : (a.site 0).val < u) (hw : (w.site 0).val < u)
    (m : Demand a w (4*b.val+j.val)) (r : Site) :
    starts u b.val ≤ j.val ∧
    ((firstFiber u (4*b.val+j.val) (w.site 0).val r.val).card : ℚ) ≤
      startRate u b.val * (2*(u-1)*2^(4*b.val+j.val) : ℕ) := by
  have d := of_decide_eq_true (startCertified hu b)
  obtain ⟨i,jj⟩ := d.2.2 j (demandReachable ha hw m)
  refine ⟨i,?_⟩
  have c := (Nat.mul_le_mul_right _ (firstCap hw r.isLt)).trans jj
  unfold startRate
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr d.1)).mpr
  exact_mod_cast c

#print axioms sparseStep
#print axioms priceOrigin
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

variable {X : Type} (p : X → Path) {w : Path} {S T : Finset X} {M : ℚ}
  {u : ℕ} (key : X → Fin u)

theorem firstTransfer {b : Fin 11} {r : Choice} (hu : Width u) (hw : (w.site 0).val < u)
    (old : Sparse p key S 0 M) (sub : T ⊆ S)
    (start : ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val)
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b.val) r) :
    r.shape ∈ activeRuns (starts u b.val) (decide (2 ≤ r.shape.first)) ∧
    Sparse p blank T (4*b.val+r.shape.finalBit)
      (M * (startRate u b.val * ((u-1:ℕ):ℚ)) * (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let z := r.site w (4*b.val)
  let n := 4*b.val+r.shape.first
  let F := firstFiber u n (w.site 0).val z.val
  have hp : ((p x).site 0).val < u := by
    change ((p x).site 0).val < u
    rw [(start x (sub hx)).2];exact (key x).isLt
  have c := priceOrigin (b:=b) (j:=⟨r.shape.first,by omega⟩) hu hp hw
    (Choice.need (models x hx) h).1 z
  refine ⟨Run.active valid h _ c.1,?_⟩
  have m := sparseStep p (fun y => (key y,read (p y) 0 n)) F old sub models
    (by omega) (by unfold n;omega) (by omega) (by
      intro y hy
      obtain ⟨e,g⟩ := start y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun eq => e (Fin.ext (g.trans eq)),?_⟩
      have v := position (p y) 0 n
      rw [zero_add,g] at v
      exact v.symm.trans (congrArg Fin.val (Choice.need (models y hy) h).2))
    (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale (n:=n) (d:=0) valid d (Nat.zero_add _) (sparseNonneg p old) ?_ rfl
  rw [h,pow_succ]
  refine c.2.trans (le_of_eq ?_)
  push_cast
  dsimp only [n]
  ring

theorem backTransfer {b a i : ℕ} {rad : ℕ} {mark : Bool} (ok : Available rad i mark)
    (old : Sparse p blank S (4*a+i+1) M) (sub : T ⊆ S) (hi : i < 4)
    (hb : b < 11) (past : a < b)
    (release : ∀ x ∈ S, Released (p x) w (4*a+i+1) rad)
    (same : ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1))
    (ne : T.Nonempty) (h : r.shape.toll=1) (models : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) :
    Sparse p blank T (4*b+r.shape.finalBit)
      (M * (prepaid rad mark * enter (b-a) r.shape.first (premium rad mark) / 4096 : ℚ) *
        (r.shape.atom 1).copies/16) := by
  obtain ⟨x,hx⟩ := ne
  have valid := Choice.valid (models x hx)
  have d : r.shape ≠ .dark := by intro eq;rw [eq] at h;contradiction
  have q := Run.span valid d
  let n := 4*b+r.shape.first-(4*a+i+1)
  have time : 4*a+i+1+n=4*b+r.shape.first := by unfold n;omega
  let z := r.site w (4*b)
  let F := fiber ((p x).site (4*a+i+1)).val n z.val
  have m := sparseStep p (fun y => read (p y) (4*a+i+1) n) F old sub models
    (by omega) time (by omega) (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have v := position (p y) (4*a+i+1) n
      rw [time,same y (sub hy) x (sub hx),(Choice.need (models y hy) h).2] at v
      exact v.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p m (Finset.Subset.refl _)
  refine scale valid d time (sparseNonneg p old) ?_ rfl
  have u := (Choice.need (models x hx) h).1
  rw [← time] at u
  have c := demandPrice (release x (sub hx)) u ok hi
    (show r.shape.first < 4 by omega) (age:=b-a) (by omega)
  have k := (Nat.mul_le_mul_right 4096 (show F.card ≤ ceiling (2^n) from fiberCap ..)).trans c
  rw [h,pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (2:ℚ)]
  exact_mod_cast k

#print axioms firstTransfer
#print axioms backTransfer
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

inductive Status where
  | centered
  | pending
  | released (a i : ℕ) (rad : ℕ) (mark : Bool)
deriving Repr, DecidableEq

namespace Status
def live : Status → Bool
  | centered => true
  | _ => false

def factor (u : ℕ) : Status → ℕ
  | centered => 1
  | pending => u-1
  | released _ _ rad mark => prepaid rad mark

def rate (u b i : ℕ) : Status → ℚ
  | centered => 1
  | pending => startRate u b
  | released a _ rad mark => enter (b-a) i (premium rad mark) / (4096:ℚ)

def guardRate : Status → ℚ
  | centered => 0
  | pending => 1/2048
  | released a _ rad mark => guard (11-a) (premium rad mark) / (2048:ℚ)

def after (b : ℕ) (r : Choice) (mark : Bool) (old : Status) : Status :=
  if r.shape = .dark then old else if (r.shape.atSlot 3).live then centered
  else released b (r.shape.finalBit-1) r.radius mark

theorem ratePos (g : Status) (u b i : ℕ) : 0 ≤ g.rate u b i := by
  cases g <;> simp only [rate,startRate] <;> positivity

theorem guardPos (g : Status) : 0 ≤ g.guardRate := by
  cases g <;> simp only [guardRate] <;> positivity

end Status

variable {X : Type} {u : ℕ} (p : X → Path) (key : X → Fin u)
  (w : Path) (S : Finset X) (b : ℕ) (M : ℚ)

def History (g : Status) : Prop :=
  (∀ x ∈ S, (p x).site (4*b) = w.site (4*b) ↔ g.live = true) ∧
  match g with
  | .centered => Sparse p blank S (4*b) M
  | .pending => Sparse p key S 0 (M/((u-1:ℕ):ℚ)) ∧
      ∀ x ∈ S, (p x).site 0 ≠ w.site 0 ∧ ((p x).site 0).val = (key x).val
  | .released a i rad mark => Sparse p blank S (4*a+i+1) (M/prepaid rad mark) ∧
      a < b ∧ i < 4 ∧ Available rad i mark ∧
      (∀ x ∈ S, Released (p x) w (4*a+i+1) rad) ∧
      ∀ x ∈ S, ∀ y ∈ S, (p x).site (4*a+i+1)=(p y).site (4*a+i+1)


theorem prepaidPos {r i : ℕ} {mark : Bool} (a : Available r i mark) :
    (0:ℚ)<prepaid r mark := by
  obtain ⟨k,_⟩ := a
  apply Nat.cast_pos.mpr; unfold prepaid;split <;> omega

theorem debit {g : Status} {r : Choice} {mark : Bool}
    (v : r.shape.valid) (d : r.shape ≠ .dark)
    (ok : Available r.radius (r.shape.finalBit-1) mark)
    (bound : Sparse p blank S (4*b+r.shape.finalBit) M)
    (m : ∀ x ∈ S, Choice.Matches (p x) w (4*b) r) :
    History p key w S (b+1) (M * prepaid r.radius mark) (g.after b r mark) := by
  constructor
  · intro x hx
    rw [Status.after,if_neg d]
    have h := (current w b (m x hx).1).2
    rw [←Choice.finish (m x hx)] at h
    split <;> simp_all only [Status.live,Bool.false_eq_true,iff_false,iff_true,Bool.not_eq_true]
  rw [Status.after,if_neg d]
  split_ifs
  · rename_i h
    have l := liveStop v h
    have y : r.radius=1 := by
      cases r with
      | plain t => simp [Choice.radius,show t.wide=false from l.2]
      | muted i o x => simp only [Choice.shape,Run.atSlot] at h;split at h <;> contradiction
    rw [l.1] at bound
    change Sparse p blank S (4*(b+1)) (M*prepaid r.radius mark)
    simpa [Nat.mul_add,prepaid,y] using bound
  rename_i h
  dsimp only
  have q := Run.span v d
  have z := prepaidPos ok
  have t : 4*b+(r.shape.finalBit-1)+1=4*b+r.shape.finalBit := by omega
  refine ⟨?_,by omega,by omega,ok,?_,?_⟩
  · rw [t,mul_div_cancel_right₀ _ z.ne']
    exact bound
  · rw [t]
    exact fun x hx => Choice.released (m x hx) d h
  · rw [t]
    exact fun x hx y hy => Choice.releasedSame (m x hx) (m y hy) d h

#print axioms debit
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def menu (g : Status) (u b : ℕ) : List Run :=
  if g.live then rootRuns else
    Run.dark :: (activeRuns (starts u b) false ++ activeRuns (starts u b) true)

def cost (g : Status) (u b : ℕ) (mark : Bool) (r : Choice) : ℚ :=
  if r.shape=.dark then 1 else g.rate u b r.shape.first * (r.shape.atom 1).copies / 16 * prepaid r.radius mark

theorem costPos (g : Status) (u b : ℕ) (mark : Bool) (r : Choice) : 0 ≤ cost g u b mark r := by
  have := g.ratePos u b r.shape.first
  unfold cost;split <;> positivity


variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status} {r : Choice}

theorem idle (old : History p key w S b M g) (sub : T ⊆ S)
    (m : ∀ x ∈ T, Models (p x) w (4*b) .dark) :
    History p key w T (b+1) M g := by
  constructor
  · intro x hx
    obtain ⟨a,z⟩ := current w b (m x hx)
    exact z.trans (a.symm.trans (old.1 x (sub hx)))
  cases g with
  | centered =>
    intro V v _
    have e : V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Bool.false_ne_true ((current w b (m x (v hx))).1.mp ((old.1 x (sub (v hx))).mpr rfl))
    simpa [e] using sparseNonneg p (show Sparse p blank S (4*b) M from old.2)
  | pending => exact ⟨sparseMono p old.2.1 sub le_rfl,fun x h => old.2.2 x (sub h)⟩
  | released a i rad mark =>
    obtain ⟨s,l,h,d,k,u⟩ := old.2
    exact ⟨sparseMono p s sub le_rfl,Nat.lt_succ_of_lt l,h,d,
      fun x hx => k x (sub hx),fun x hx y hy => u x (sub hx) y (sub hy)⟩

theorem advance (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ x ∈ S, ((p x).site 0).val < u) (hb : b < 11)
    (old : History p key w S b M g) (sub : T ⊆ S) (ne : T.Nonempty)
    (m : ∀ x ∈ T, Choice.Matches (p x) w (4*b) r) (mark : Bool)
    (ok : Available r.radius (r.shape.finalBit-1) mark) :
    r.shape ∈ menu g u b ∧ History p key w T (b+1) (M*cost g u b mark r) (g.after b r mark) := by
  obtain ⟨x,hx⟩ := ne
  have v := Choice.valid (m x hx)
  have e := (current w b (m x hx).1).1.symm.trans (old.1 x (sub hx))
  rw [←Choice.outset (m x hx)] at e
  by_cases d : r.shape=.dark
  · have f1 : r=.plain .dark := by cases r <;> simp [Choice.shape] at d ⊢;exact d
    subst r
    simp only [Choice.shape] at e
    have f : g.live=false := Bool.eq_false_iff.mpr fun z => Bool.false_ne_true (e.mpr z)
    simp only [Choice.shape,menu,f,Bool.false_eq_true,if_false,List.mem_cons,true_or,cost,if_true,
      Status.after,mul_one,true_and]
    exact idle old sub (fun y hy => (m y hy).1)
  have span := Run.span v d
  suffices h : r.shape ∈ menu g u b ∧ Sparse p blank T (4*b+r.shape.finalBit)
      (M * g.rate u b r.shape.first * (r.shape.atom 1).copies/16) by
    have t := debit p key w T b _ (g:=g) v d ok h.2 m
    rw [cost,if_neg d]
    exact ⟨h.1,by convert t using 1;ring⟩
  by_cases live : g.live=true
  · obtain ⟨mem,_,t⟩ := liveRuns v (e.mpr live)
    rw [menu,if_pos live]
    refine ⟨mem,?_⟩
    cases g <;> try contradiction
    rw [Status.rate,mul_one]
    cases r with
    | plain rr => exact rootTransfer p old.2 sub (by omega) v d t (fun y hy => (m y hy).1)
    | muted => contradiction
  have t := incomingRuns d (mt e.mp live)
  have c := (Choice.need (m x hx) t).1
  have z := priceOrigin (b:=⟨b,hb⟩) (j:=⟨r.shape.first,by omega⟩)
    hu (hp x (sub hx)) hw c (w.site 0)
  have mem := Run.active v t (starts u b) z.1
  constructor
  · rw [menu,if_neg live,List.mem_cons,List.mem_append]
    right
    cases h : decide (2 ≤ r.shape.first) <;> rw [h] at mem
    · exact Or.inl mem
    · exact Or.inr mem
  cases g with
  | centered => contradiction
  | pending =>
    have a := firstTransfer p key (b:=⟨b,hb⟩) hu hw old.2.1 sub old.2.2 ⟨x,hx⟩ t m
    simp only [Status.rate]
    have hu' : 0 < u-1 := by rcases hu with rfl|rfl|rfl <;> decide
    have u' : 0 < ((u-1:ℕ):ℚ) := by exact_mod_cast hu'
    convert a.2 using 1
    field_simp
  | released a i wide tag =>
    obtain ⟨s,l,h,ok',k,j⟩ := old.2
    have a' := backTransfer p ok' s sub h hb l k j ⟨x,hx⟩ t m
    have z' := prepaidPos ok'
    simp only [Status.rate]
    convert a' using 1
    field_simp

#print axioms advance
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {X K : Type} {u d : ℕ} {p : X → Path} {key : X → K} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status}

variable {id : X → Fin u}

theorem totalHistory {b : ℕ} (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S b M g) : (S.card:ℚ) ≤ M := by
  cases g with
  | centered => exact sparseCount old.2
  | released a i wide mark =>
    have h := sparseCount old.2.1
    have c : 1 ≤ (prepaid wide mark:ℚ) := by
      have h := prepaidPos old.2.2.2.2.1
      have u := Nat.cast_pos.mp h
      exact_mod_cast (show 1≤prepaid wide mark from u)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg S.card) c).trans
      ((le_div_iff₀ (show (0:ℚ) < prepaid wide mark by linarith)).mp h)
  | pending =>
    have k := tailCount old.2.1 (Finset.Subset.refl S) (fun x => (id x,read (p x) 0 (44-0)))
      ((univ.erase (⟨(w.site 0).val,hw⟩ : Fin u)) ×ˢ univ)
      (fun x hx => mem_product.mpr ⟨mem_erase.mpr ⟨exclude hw old.2.2 x hx,mem_univ _⟩,mem_univ _⟩)
      (fun _ _ _ _ e => Prod.mk.inj e)
    rw [card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fin,
      bitCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at k
    have z : 0 < ((u-1:ℕ):ℚ) := by rcases hu with rfl|rfl|rfl <;> norm_num
    refine le_of_mul_le_mul_right ?_ (show (0:ℚ) < 2^(44-0) by positivity)
    exact k.trans (le_of_eq (by field_simp))

def Status.pairRate : Status → ℚ
  | .centered => 0
  | .pending => 1/2048
  | .released a _ rad mark => enter (11-a) 0 (premium rad mark) / (2048:ℚ)
theorem Status.pairPos (g : Status) : 0 ≤ g.pairRate := by
  cases g <;> simp only [Status.pairRate] <;> positivity

theorem endCount (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) (sub : T ⊆ S)
    (r : Site) (hr : r ≠ w.site 44) (pair : Bool)
    (supp : if pair then ∀ x ∈ T, Demand (p x) w 44 else Support ((r.val:ℤ)-(w.site 44).val))
    (same : ∀ x ∈ T, (p x).site 44 = r) :
    (T.card:ℚ) ≤ M*(if pair then g.pairRate else g.guardRate) := by
  have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
  rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero];apply mul_nonneg nz;split;exact g.pairPos;exact g.guardPos
  cases g with
  | centered => exact absurd ((same x hx).symm.trans ((old.1 x (sub hx)).mpr rfl)) hr
  | pending =>
    let F := firstFiber u 44 (w.site 0).val r.val
    have k := tailCount old.2.1 sub (fun y => (id y,read (p y) 0 44)) F (by
      intro y hy
      obtain ⟨e,h⟩ := old.2.2 y (sub hy)
      refine mem_filter.mpr ⟨mem_univ _,fun g => e (Fin.ext (h.trans g)),?_⟩
      have q := position (p y) 0 44
      rw [zero_add,same y hy,h] at q
      exact q.symm) (fun _ _ _ _ e => Prod.mk.inj e)
    have f : (F.card:ℚ)*2048 ≤ ((u-1:ℕ):ℚ)*2^44 := by exact_mod_cast initialGuard hu hw r.isLt
    have z : 0 < ((u-1:ℕ):ℚ) := by rcases hu with rfl|rfl|rfl <;> norm_num
    simp only [Status.guardRate,Status.pairRate,ite_self]
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-0) by positivity)
    field_simp
    rw [Nat.sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left f nz]
  | released a i wide tag =>
    have t := old.2.2.1
    have j := old.2.2.2.1
    have o := old.2.2.2.2.1
    have u := old.2.2.2.2.2.1
    have l := old.2.2.2.2.2.2
    let d := 4*a+i+1
    have gap : 4*a+i+1+(44-d)=44 := by unfold d;omega
    let F := fiber ((p x).site d).val (44-d) r.val
    have k := tailCount old.2.1 sub (fun y => read (p y) d (44-d)) F (by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have q := position (p y) (4*a+i+1) (44-d)
      rw [gap,same y hy,l y (sub hy) x (sub hx)] at q
      exact q.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
    have b : ceiling (2^(44-d))*2048 ≤ prepaid wide tag *
        (if pair then enter (11-a) 0 (premium wide tag) else guard (11-a) (premium wide tag)) * 2^(44-d) := by
      split
      · rename_i e;rw [if_pos e] at supp
        have h := supp x hx
        rw [←gap] at h
        have g := demandPrice (u x (sub hx)) h o j (show 0<4 by decide) (age:=11-a) (by omega)
        rw [←Nat.mul_assoc,Nat.mul_right_comm _ 2] at g
        omega
      · rename_i e;rw [if_neg e,←same x hx,←gap] at supp
        exact guardPrice (u x (sub hx)) supp o j (by omega)
    have f : (F.card:ℚ)*2048 ≤ (prepaid wide tag:ℚ) *
        ((if pair then enter (11-a) 0 (premium wide tag) else guard (11-a) (premium wide tag)):ℕ) * 2^(44-d) := by
      exact_mod_cast (Nat.mul_le_mul_right 2048 (show F.card ≤ _ from fiberCap ..)).trans b
    have z := prepaidPos o
    refine le_of_mul_le_mul_right (k.trans ?_) (show (0:ℚ) < 2^(44-d) by positivity)
    cases pair <;> simp only [Status.guardRate,Status.pairRate,Bool.false_eq_true,if_false,if_true] at f ⊢
    all_goals
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left f nz]

#print axioms totalHistory
#print axioms endCount
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Status}
theorem validGuard (g : Status) : (g.live.toNat:ℚ) + 6*g.guardRate ≤ 1 := by
  cases g with
  | pending | centered => norm_num [Status.live,Status.guardRate]
  | released a i wide mark =>
    cases mark <;> simp only [Status.live,Status.guardRate,guard] <;>
      split_ifs <;> norm_num

theorem terminalLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) :
    Bounds (w.site 44) (distribution p S M (w.site 44)) g.live.toNat g.guardRate ∧
    ∀ r, (countSite p S r:ℚ) ≤ M*distribution p S M (w.site 44) r := by
  have m := totalHistory hu hw old
  have nz := (Nat.cast_nonneg S.card).trans m
  have f : (S.card:ℚ)/M ≤ 1 := div_le_one_of_le₀ m nz
  have pos (r : Site) : 0 ≤ (if r=w.site 44+1 then 1-S.card/M else 0) := by
    split <;> linarith
  have c (r : Site) : (countSite p S r:ℚ) ≤ S.card := by
    exact_mod_cast card_filter_le S (fun x => (p x).site 44=r)
  have e : w.site 44 ≠ w.site 44+1 := by
    intro q
    have : (0:Site)=1 := add_left_cancel ((add_zero _).trans q)
    contradiction
  refine ⟨⟨fun r => add_nonneg (by positivity) (pos _),?_,?_,?_,validGuard _⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun x => (p x).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · rw [distribution,if_neg e,add_zero]
    by_cases h : g.live=true
    · rw [h,Bool.toNat_true,Nat.cast_one]
      exact div_le_one_of_le₀ ((c _).trans m) nz
    have z : countSite p S (w.site 44)=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact h ((old.1 x a).mp b)
    rw [z,Nat.cast_zero,zero_div];positivity
  · intro r h
    have z := regionEnd (w.site 44)
    have ne : r ≠ w.site 44+1 := by intro eq;subst r;exact z.2 h
    have nr : r ≠ w.site 44 := by intro eq;subst r;exact z.1 h
    rw [distribution,if_neg ne,add_zero]
    by_cases a : M=0
    · rw [a,div_zero];exact g.guardPos
    apply (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm a))).mpr
    rw [mul_comm]
    exact endCount hu hw old (filter_subset (fun x => (p x).site 44=r) S) r nr false (nearby h)
      (fun _ hx => (mem_filter.mp hx).2)
  · intro r
    rw [distribution,mul_add]
    by_cases a : M=0
    · rw [a,zero_mul,zero_mul,add_zero];exact (c r).trans (m.trans a.le)
    rw [mul_div_cancel₀ _ a]
    exact le_add_of_nonneg_right (mul_nonneg nz (pos _))
#print axioms terminalLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
variable {X K : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {d t : ℕ}
theorem project {key : X → K} {B : Type} [DecidableEq B] (f : X → B) (F : Finset B)
    (old : Sparse p key S d M) (sub : T ⊆ S) (ht : d≤t) (he : t≤44)
    (h : ∀ x ∈ T, f x ∈ F)
    (agreement : ∀ x ∈ T, ∀ y ∈ T, f x=f y →
      key x=key y ∧ read (p x) d (t-d) = read (p y) d (t-d)) :
    Sparse p blank T t (F.card*M/2^(t-d)) := by
  intro U u e
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,show 44-t+(t-d)=44-d by omega]
  refine groupCount f U F (fun x hx => h x (u hx)) M _ ?_
  intro V v same
  apply old V (v.trans (u.trans sub))
  intro x hx y hy
  have a := agreement x (u (v hx)) y (u (v hy)) (same x hx y hy)
  refine ⟨a.1,?_⟩
  intro i lo hi
  by_cases pre : i < t
  · have q := congrFun a.2 (⟨i-d,by omega⟩ : Fin (t-d))
    simp only [read,show d+(i-d)=i by omega] at q
    exact q
  exact (e x (v hx) y (v hy)).2 i (by omega) hi
def siteRate (n : ℕ) := (ceiling (2^n):ℚ)/2^n
theorem pin (old : Sparse p blank S d M) (sub : T ⊆ S) (ht : d≤t) (he : t≤44)
    {x y : Site} (a : ∀ v ∈ T, (p v).site d=x) (b : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M * siteRate (t-d)) := by
  have h := project (fun v => read (p v) d (t-d)) (fiber x.val (t-d) y.val) old sub ht he
    (by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := position (p v) d (t-d)
      rw [Nat.add_sub_of_le ht,a v hv,b v hv] at e
      exact e.symm) (fun _ _ _ _ e => ⟨rfl,e⟩)
  apply sparseMono p h (Subset.refl _)
  rw [siteRate,←mul_div_assoc,mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiberCap ..))
    (sparseNonneg p old)) (by positivity)
theorem ownerPin {u : ℕ} {key : X → Fin u} {x y : Site}
    (old : Sparse p key S 0 M) (sub : T ⊆ S) (hx : x.val < u) (he : t≤44)
    (a : ∀ v ∈ T, (p v).site 0 ≠ x ∧ ((p v).site 0).val=(key v).val)
    (b : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M * ((ceiling (u*2^t) - 2^t/2049:ℕ):ℚ)/2^t) := by
  have h := project (fun v => (key v,read (p v) 0 t)) (firstFiber u t x.val y.val)
    old sub (Nat.zero_le _) he (by
      intro v hv
      obtain ⟨m,n⟩ := a v hv
      refine mem_filter.mpr ⟨mem_univ _,fun e => m (Fin.ext (n.trans e)),?_⟩
      have e := position (p v) 0 t
      rw [zero_add,n,b v hv] at e
      exact e.symm) (fun _ _ _ _ e => Prod.mk.inj e)
  apply sparseMono p h (Subset.refl _)
  rw [Nat.sub_zero,mul_comm M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (firstCap hx y.isLt))
    (sparseNonneg p old)) (by positivity)
#print axioms pin
#print axioms ownerPin
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {b t u : ℕ}
    {key : X → Fin u} {w : Path} {g : Status}
def startPin (u b t : ℕ) : Status → ℚ
  | .centered => siteRate (t-4*b)
  | .pending => ((ceiling (u*2^t)-2^t/2049:ℕ):ℚ) / (2^t*((u-1:ℕ):ℚ))
  | .released a i rad mark => siteRate (t-(4*a+i+1))/prepaid rad mark
def ready (b t : ℕ) : Status → Prop
  | .centered => 4*b≤t
  | .pending => True
  | .released a i _ _ => 4*a+i+1≤t
theorem initialPin (hw : (w.site 0).val < u)
    (old : Paired.History p key w S b M g) (sub : T ⊆ S) (ht : ready b t g) (he : t≤44)
    {y : Site} (c : ∀ v ∈ T, (p v).site t=y) :
    Sparse p blank T t (M*startPin u b t g) := by
  cases g with
  | centered => exact pin old.2 sub ht he (fun v hv => (old.1 v (sub hv)).mpr rfl) c
  | pending =>
    have h := ownerPin old.2.1 sub hw he (fun v hv => old.2.2 v (sub hv)) c
    apply sparseMono p h (Subset.refl _)
    unfold startPin;exact le_of_eq (by ring)
  | released a i rad mark =>
    by_cases e : T.Nonempty
    · obtain ⟨v,hv⟩ := e
      have same := old.2.2.2.2.2.2
      have h := pin old.2.1 sub ht he (fun x hx => same x (sub hx) v (sub hv)) c
      apply sparseMono p h (Subset.refl _)
      unfold startPin;exact le_of_eq (by ring)
    intro U h _
    have z : U=∅ := eq_empty_of_forall_notMem (fun x hx => e ⟨x,h hx⟩)
    have h0 := sparseNonneg p old.2.1
    rw [z,card_empty,Nat.cast_zero,zero_mul,startPin,←mul_div_assoc,mul_div_right_comm]
    exact mul_nonneg h0 (by unfold siteRate;positivity)

abbrev Pin := ℕ × Site
def visits (a : Path) (l : List Pin) := ∀ e ∈ l, a.site e.1=e.2
def valid : ℕ → List Pin → Prop
  | _,[] => True
  | s,e::l => s≤e.1 ∧ e.1≤44 ∧ valid e.1 l
def factor : ℕ → List Pin → ℚ
  | _,[] => 1
  | s,e::l => siteRate (e.1-s)*factor e.1 l
theorem chain (old : Sparse p blank T t M) {y : Site} (c : ∀ v ∈ T, (p v).site t=y)
    (l : List Pin) (hl : valid t l) (h : ∀ x ∈ T, visits (p x) l) :
    (T.card:ℚ) ≤ M*factor t l := by
  induction l generalizing t y M with
  | nil => rw [factor,mul_one];exact sparseCount old
  | cons e l ih =>
    rw [valid] at hl
    have v (x : X) (hx : x ∈ T) := h x hx e List.mem_cons_self
    have z := pin old (Subset.refl _) hl.1 hl.2.1 c v
    rw [factor,←mul_assoc]
    exact ih z v hl.2.2 (fun x hx a ha => h x hx a (List.mem_cons_of_mem _ ha))
#print axioms initialPin
#print axioms chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
variable {H X Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]
def observe (s : Finset H) (f : H → X → Y) (x : H → X) := fun j : ↥s => f j.val (x j.val)
def fiberBox (s : Finset H) (f : H → X → Y) (B : H → Finset X) (z : ↥s → Y) (j : H) :=
  if h : j ∈ s then (B j).filter (fun x => f j x=z ⟨j,h⟩) else B j
theorem subsetMass (s : Finset H) (f : H → X → Y) (B : H → Finset X)
    (M : H → ℚ) (π : ↥s → Y → ℚ)
    (onS : ∀ j : ↥s, ∀ y, (((B j.val).filter (fun x => f j.val x=y)).card:ℚ) ≤ M j.val*π j y)
    (offS : ∀ j ∉ s, ((B j).card:ℚ) ≤ M j)
    (F : (↥s → Y) → ℚ) (nn : ∀ z, 0≤F z) :
    (∑ x ∈ Fintype.piFinset B, F (observe s f x)) ≤
      (∏ j, M j) * ∑ z, (∏ j, π j (z j))*F z := by
  rw [←sum_fiberwise (s:=Fintype.piFinset B) (g:=observe s f),mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc]
  have eq : ((Fintype.piFinset B).filter fun x => observe s f x=z) =
      Fintype.piFinset (fiberBox s f B z) := by
    ext x
    rw [mem_filter,Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · rintro ⟨b,e⟩ j
      rw [fiberBox]
      split
      · rename_i h
        exact mem_filter.mpr ⟨b j,congrFun e ⟨j,h⟩⟩
      exact b j
    intro m
    constructor
    · intro j
      have k := m j
      rw [fiberBox] at k
      split at k
      · exact (mem_filter.mp k).1
      exact k
    funext j
    have k := m j.val
    rw [fiberBox,dif_pos j.property] at k
    exact (mem_filter.mp k).2
  have k : (∑ x ∈ (Fintype.piFinset B).filter (fun x => observe s f x=z), F (observe s f x)) =
      ∑ _x ∈ (Fintype.piFinset B).filter (fun x => observe s f x=z), F z :=
    sum_congr rfl fun _ hx => congrArg F (mem_filter.mp hx).2
  rw [k,eq,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
  apply mul_le_mul_of_nonneg_right _ (nn z)
  let ν := fun j => if h : j ∈ s then π ⟨j,h⟩ (z ⟨j,h⟩) else 1
  have q : (∏ j, ν j) = ∏ j, π j (z j) := by
    rw [←prod_subset (subset_univ s) (show ∀ j ∈ univ, j ∉ s → ν j=1 from
      fun j _ hj => dif_neg hj),prod_subtype s (fun _ => Iff.rfl)]
    apply prod_congr rfl
    intro j _
    exact dif_pos j.property
  rw [←q,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro j _
  by_cases h : j ∈ s
  · rw [fiberBox,dif_pos h,show ν j=π ⟨j,h⟩ (z ⟨j,h⟩) from dif_pos h]
    exact onS ⟨j,h⟩ _
  rw [fiberBox,dif_neg h,show ν j=1 from dif_neg h,mul_one]
  exact offS j h
#print axioms subsetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 8100
variable {H X : Type} [Fintype H] [DecidableEq H]
def home (e : Bool) : ℚ := if e then 1 else 0
def away (e : Bool) : ℚ := if e then 0 else 1/6
def side (x : Site) (e : Bool) := fill x (home e) (away e)
def jointPrice (e : H → Bool) := packedOne (fun j => home (e j)) (fun j => away (e j))
theorem jointMoment (x : Site) (e : H → Bool) :
    (∑ z : Sample H, (∏ j, draws (fun i => side x (e i)) j (z j))*fraction x z) =
      jointPrice e := by
  have k := firstFlat x (fun j => side x (e j)) (fun j => away (e j))
    (fun _ => fillFlat ..)
  rw [onePack] at k
  simp only [side,fillCenter,moment,Masks.average,pow_one] at k
  exact k
theorem priceWitness (s : Finset H) (f : H → X → Site × Column) (B : H → Finset X)
    (M : H → ℚ) (x : Site) (e : ↥s → Bool)
    (onS : ∀ j : ↥s, ∀ y, (((B j.val).filter (fun a => f j.val a=y)).card:ℚ) ≤
      M j.val*draws (fun i => side x (e i)) j y)
    (offS : ∀ j ∉ s, ((B j).card:ℚ) ≤ M j) :
    (∑ a ∈ Fintype.piFinset B, fraction x (observe s f a)) ≤
      (∏ j, M j) * jointPrice e := by
  rw [←jointMoment x]
  exact subsetMass s f B M (draws (fun i => side x (e i))) onS offS (fraction x) (fractionPos x)
#print axioms priceWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
end
section
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset
variable {H : Type} [DecidableEq H] {a : H → End} {b : End}
theorem fourGuard (h : Guard a b) :
    ∃ s : Finset H, s.card ≤ 4 ∧ Guard (fun j : ↥s => a j.val) b ∧ ∀ j ∈ s, Affects (a j) b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,r⟩ := h
  rcases r with ⟨z,hz⟩|r
  · let s : Finset H := {x,y,z}
    have v : s.card ≤ 4 := by
      have l := card_insert_le x ({y,z} : Finset H)
      have k := card_insert_le y ({z} : Finset H)
      rw [card_singleton] at k
      unfold s;omega
    refine ⟨s,v,⟨⟨⟨x,by simp [s]⟩,hx⟩,⟨⟨y,by simp [s]⟩,hy⟩,.inl ⟨⟨z,by simp [s]⟩,hz⟩⟩,?_⟩
    intro j e
    simp only [s,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hy))
    exact .inl hz
  choose f hf using r
  let s : Finset H := {x,y,f false,f true}
  have v : s.card ≤ 4 := by
    have l := card_insert_le x ({y,f false,f true} : Finset H)
    have k := card_insert_le y ({f false,f true} : Finset H)
    have i := card_insert_le (f false) ({f true} : Finset H)
    rw [card_singleton] at i
    unfold s;omega
  refine ⟨s,v,⟨⟨⟨x,by simp [s]⟩,hx⟩,⟨⟨y,by simp [s]⟩,hy⟩,.inr fun d =>
    ⟨⟨f d,by cases d <;> simp [s]⟩,hf d⟩⟩,?_⟩
  intro j e
  simp only [s,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|q|q
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hy))
  · rw [q];exact .inr (.inr (.inr ⟨false,hf false⟩))
  rw [q];exact .inr (.inr (.inr ⟨true,hf true⟩))
#print axioms fourGuard
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
end
section
namespace Alias29.FastEnd
open FastRows Alphabet
set_option linter.unusedVariables false
def fields (b x y z w : Nat) :=
  let n := cap b+1
  (8 * ((if n ≤ x then cnt b n n n n else 0)) + (
    4 * ((if n ≤ y then cnt b x n n n else 0)) + (
    2 * ((if n ≤ z then cnt b x y n n else 0)) + (
    1 * ((if n ≤ w then cnt b x y z n else 0)) + (
    0)))),
   1 * (cnt b x y z w),
   8 * ((if n ≤ x then cnt b n n n n else 0)) + (
    8 * ((if n ≤ y then cnt b n n n n else 0)) + (
    8 * ((if n ≤ z then cnt b n n n n else 0)) + (
    8 * ((if n ≤ w then cnt b n n n n else 0)) + (
    8 * (cnt b x n n n) + (
    8 * (cnt b n y n n) + (
    8 * (cnt b n n z n) + (
    8 * (cnt b n n n w) + (
    4 * ((if n ≤ y then cnt b n n n n else 0)) + (
    2 * ((if n ≤ z then cnt b n y n n else 0)) + (
    1 * ((if n ≤ w then cnt b n y z n else 0)) + (
    4 * ((if n ≤ z then cnt b n n n n else 0)) + (
    2 * ((if n ≤ w then cnt b n n z n else 0)) + (
    4 * ((if n ≤ w then cnt b n n n n else 0)) + (
    0)))))))))))))),
   1 * (cnt b n y z w) + (
    2 * (cnt b n n z w) + (
    4 * (cnt b n n n w) + (
    8 * (cnt b n n n n) + (
    0)))))
def degree (b x y z w : Nat) :=
  let bit := fun i => if i ≤ cap b then 1 else 0
  bit x + (bit y + (bit z + (bit w + 0)))
def fieldVal (k j b d X x y z w : Nat) : Int :=
  if degree b x y z w=d then
    let a := fields b x y z w
    ((a.1+a.2.1*X)^k * (a.2.2.1+a.2.2.2*X)^j : Nat)
  else 0
def axisCode (n i v : Nat) := 65536^(i*v) + 65536^(i*n)
def projectAll (b : Nat) := acc (fun j =>
  let a := _root_.Alias29.Alphabet.word (lookup b) j
  let n := cap b+1
  axisCode n 1 (digit a 0) * axisCode n 10 (digit a 1) *
    axisCode n 100 (digit a 2) * axisCode n 1000 (digit a 3)) (radix b)
def projChunk (b z w : Nat) :=
  (projectAll b >>> (1600*(z+10*w))) % (2^1600)
def fastMass (b x y z w : Nat) :=
  (projChunk b z w >>> (16*(x+10*y))) % 65536

def evaluate (k j b d X : Nat) :=
  total (fun x => total (fun y => total (fun z => total (fun w =>
    let c := fastMass b x y z w
    if c=0 then 0 else (c:Int)*fieldVal k j b d X x y z w) 10) 10) 10) 10
end Alias29.FastEnd
end
section
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K S : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def part (x : K × Coord → Label) : Finset Table :=
  univ.filter (w.observes a u x)
def event : Finset Table := (box (w.build a u).excluded).biUnion (w.part a u)

set_option linter.constructorNameAsVariable false in
theorem observed_law
    (base : ∀ x y, u.base x = u.base y)
    (valid : ∀ r ∈ w.requests a u (original (w.build a u)), w.legitimate a r)
    (askedAll : ∀ p, examined a p → w.read p ∈ w.requests a u (original (w.build a u)))
    (T : Table) (ht : w.FromTable a u T)
    (record : ∀ r ∈ w.domain a u, output (w.hidden a) r (w.answer a u T r) =
      output (w.hidden a) r (u.fixed r))
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded) :
    Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) := by
  have covers := w.covered a u valid askedAll
  have eq (y) (hy : y ∈ box (w.build a u).excluded) :
      w.part a u y = Slice.group (w.refined a u covers) y := by
    ext t
    simp only [w.group_iff a u covers hy t,part,mem_filter,mem_univ,true_and]
  have union : w.event a u =
      (box (w.build a u).excluded).biUnion (Slice.group (w.refined a u covers)) :=
    Finset.biUnion_congr rfl eq
  have hp : 0 < Slice.prob (w.event a u) := by
    have witness : T ∈ w.event a u := by
      rw [event,mem_biUnion]
      refine ⟨original (w.build a u),admitted _,?_⟩
      simp only [part,mem_filter,mem_univ,true_and]
      exact ⟨w.actual_mark a u T ht,record⟩
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨T,witness⟩)) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [union] at hp ⊢
  rw [eq x hx]
  exact w.refined_law a u base covers hx hp

#print axioms observed_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
end
section
namespace Alias29.PairLite
open FastRows
set_option linter.unusedVariables false
abbrev Mask := Fin 4 → Bool
def totalCost (b : Nat) (G : Nat → Nat → Nat → Nat → Int) :=
  total (fun x => total (fun y => total (fun z => total (fun w =>
    let c := FastEnd.fastMass b x y z w
    if c=0 then 0 else (c:Int)*G x y z w) 10) 10) 10) 10
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k)*fall n k
def starts (u b : Nat) := if b=0 then 4 else if b=1 then
  (if u=16 then 3 else if u=32 then 2 else 1) else 0
def roleCount (m : Mask) (a : Bool) :=
  if a then (if m 2 then 2 else 0)+(if m 3 then 2 else 0)
  else (if m 0 then 2 else 0)+(if m 1 then 2 else 0)
def signAxis (w x : Bool) : Int := if w then if x then 1 else 0 else if x then -1 else 1
variable (b : Nat) (v : Bool) (R : Nat)
def center (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 8*(cnt b n n n n) else 0) + (if n≤y then 4*(cnt b x n n n) else 0) + (if n≤z then 2*(cnt b x y n n) else 0) + (if n≤w then 1*(cnt b x y z n) else 0) + 1*(cnt b x y z w)*R
def offer0 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(cnt b x n n n)) +
    ((if n≤y then 8*(cnt b n n n n) else 0) + ((if n≤z then 4*(cnt b n y n n) else 0) + ((if n≤w then 2*(cnt b n y z n) else 0) + (2*(cnt b n y z w)*R + 0)))))
def offer1 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n y n n)) +
    ((if n≤z then 8*(cnt b n n n n) else 0) + ((if n≤w then 4*(cnt b n n z n) else 0) + (4*(cnt b n n z w)*R + 0))))
def offer2 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n z n)) +
    ((if n≤w then 8*(cnt b n n n n) else 0) + (8*(cnt b n n n w)*R + 0)))
def offer3 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n n w)) +
    (16*(cnt b n n n n)*R + 0))

def factorAt (lo : Bool) (p : Nat) := if lo then 0 else p
def reserve (m lo : Bool) (b p : Nat) :=
  if m then if lo then 0 else 128*radix b*(16*radix b+p) else 2
def power (n p : Nat) := if n=0 then 1 else p^n
variable (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask)

def calcTerm (x y z w : Nat) :=
  let s := starts u b
  let a := offer0 b v R x y z w
  let c := offer1 b v R x y z w
  let e := offer2 b v R x y z w
  let f := offer3 b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := reserve (m 0) (decide (0<s)) b a * (reserve (m 1) (decide (1<s)) b c *
    (reserve (m 2) (decide (2<s)) b e * reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  fall (n true) h * fall (n false) l *
    (power k (center b R x y z w) * (power (n true-h) high * power (n false-l) low)) * part

def calcOrient (x y z w : Nat) :=
  signAxis (d 0) (decide (x≤cap b)) * (signAxis (d 1) (decide (y≤cap b)) *
    (signAxis (d 2) (decide (z≤cap b)) * signAxis (d 3) (decide (w≤cap b))))
def calcSum :=
  totalCost b fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else a * calcTerm u b k n v R m x y z w

end Alias29.PairLite
end
section

/-! Alias29 uses the 92-bit split salt and the exact 131-based radices.
These results concern lists of digits and bytes, not an instruction image. -/
namespace Alias29.Wire
open Alt131 Alt131.Wire ShrincsGolfCandidate.S2795.FracCodec
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 50000

def matchBits (a b : Bool) : List ℕ :=
  let s := a.toNat
  let t := b.toNat
  [7] ++ ([6,9,9,4,4].take (3+s+t)).reverse ++
  [0,5,5,6,7,9,8,6,0] ++ ([6,8,9,7,6,5,4,4].take (8-s)).reverse ++
  [0,5,5,6,7,9,9,6,0] ++ ([8,7,6,4,4,4].take (6-t)).reverse

def path (a b : Bool) := (matchBits a b).map (fun k => 2^(120-k))
theorem all_shapes (a b : Bool) :
    (matchBits a b).sum = 206 ∧ (path a b).length = 36 ∧
    (path a b).prod = 2^4114 := by
  cases a <;> cases b <;> decide +kernel

theorem radices :
    T_MSG = 108098 ∧ radix = 131 * 2^120 ∧
    tail = [1,1,1,1,10,9,10,12,422,509,79,78,79,78,8,1,135] ++ List.replicate 168 131 ∧
    tail.length = 185 ∧ 256^155 < tail.prod ∧ tail.prod < 256^156 ∧
    lowRad.length = 143 ∧ lowRad.prod = 256^2599 ∧ 2599+156 = 2755 ∧
    131*2^119 ≤ 54398*79*2^104 ∧ 131*2^119 ≤ 55563*78*2^104 ∧
    radix ≤ 5*2^19*T_MSG*509*2^80 := by decide +kernel

theorem bytes_read (bs : List (Fin 256)) : bytes bs.length (readLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, readLE, bytes, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt b.isLt, zero_add, ih, List.cons.injEq]
    exact ⟨Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]),rfl⟩

theorem remove_valid {rs xs : List ℕ} {r : ℕ} (i : ℕ) (hi : i ≤ rs.length)
    (v : valid (put i r rs) xs = true) :
    ∃ x ys, x < r ∧ valid rs ys = true ∧ xs = put i x ys := by
  induction i generalizing rs xs with
  | zero =>
    cases xs with
    | nil => simp [put,valid] at v
    | cons x ys =>
      obtain ⟨a,b⟩ := valid_cons.mp v
      exact ⟨x,ys,a,b,rfl⟩
  | succ i ih =>
    cases rs with
    | nil => simp at hi
    | cons a rs =>
      cases xs with
      | nil => simp [put,valid] at v
      | cons b xs =>
        obtain ⟨h,t⟩ := valid_cons.mp v
        obtain ⟨x,ys,hx,vy,rfl⟩ := ih (rs := rs) (by simpa using hi) t
        exact ⟨x,b::ys,hx,valid_cons.mpr ⟨h,vy⟩,rfl⟩

def Good (f : Fields) : Prop :=
  f.r < 2^92 ∧ valid lowFields f.low = true ∧ valid highFields f.high = true

theorem forward {f : Fields} (h : Good f) :
    (pack f).length = 2755 ∧ unpack (pack f) = some f :=
  all_salts f h.1 h.2.1 h.2.2

theorem top_cut (s y u : ℕ) :
    checkedJoin s y u = some (rebuild s y u) ↔
    u < Bucket.Q ∨ u = Bucket.Q ∧ Bucket.rem5 s y < 2 := by
  rw [Bucket.succeeds]
  unfold Bucket.count
  split <;> omega

theorem unpad {rs xs : List ℕ} (h : valid (1::rs) xs = true) :
    ∃ ys, valid rs ys = true ∧ xs = 0 :: ys := by
  cases xs with
  | nil => simp [valid] at h
  | cons x ys =>
    obtain ⟨a,b⟩ := valid_cons.mp h
    exact ⟨ys,b,by rw [show x = 0 by omega]⟩

theorem restore_valid {lo hi : List ℕ} (l : valid lowRad lo = true)
    (h : valid tail hi = true) :
    Good (restore lo hi) ∧ lows (restore lo hi) = lo ∧ highs (restore lo hi) = hi := by
  rw [show lowRad = put 141 (2^88) (put 134 16 lowFields) by decide +kernel] at l
  rw [show tail = 1::1::1::1::put 11 1 highFields by decide +kernel] at h
  obtain ⟨a,xs,ha,vx,rfl⟩ := remove_valid 141 (by decide +kernel) l
  obtain ⟨b,ys,hb,vy,rfl⟩ := remove_valid 134 (by decide +kernel) vx
  obtain ⟨w1,h1,rfl⟩ := unpad h
  obtain ⟨w2,h2,rfl⟩ := unpad h1
  obtain ⟨w3,h3,rfl⟩ := unpad h2
  obtain ⟨w4,h4,rfl⟩ := unpad h3
  obtain ⟨c,zs,hc,vz,rfl⟩ := remove_valid 11 (by decide +kernel) h4
  have hc0 : c = 0 := by omega
  subst c
  let f : Fields := ⟨ys,zs,a + b*2^88⟩
  have hr : f.r < 2^92 := by dsimp [f]; omega
  have hl : lows f = put 141 a (put 134 b ys) := by
    unfold lows
    rw [show f.r % 2^88 = a by dsimp [f]; omega,
      show f.r / 2^88 % 16 = b by dsimp [f]; omega]
  have hh : highs f = 0::0::0::0::put 11 0 zs := by
    unfold highs
    rw [Nat.div_eq_of_lt hr]
    rfl
  rw [← hl, ← hh, restore_ok f hr (by rw [hl]; exact
    (show valid lowRad _ = true from by rw [show lowRad = put 141 (2^88) (put 134 16 lowFields) by decide +kernel]; exact l))
    (by rw [hh, show tail = 1::1::1::1::put 11 1 highFields by decide +kernel]
        exact valid_cons.mpr ⟨by decide,valid_cons.mpr ⟨by decide,valid_cons.mpr
          ⟨by decide,valid_cons.mpr ⟨by decide,h4⟩⟩⟩⟩)]
  exact ⟨⟨hr,vy,vz⟩,rfl,rfl⟩

theorem reverse {bs : List (Fin 256)} {f : Fields} (h : unpack bs = some f) :
    Good f ∧ pack f = bs := by
  unfold unpack at h
  split at h
  · rename_i size
    dsimp only at h
    cases e : decodeChecked tail (readLE bs / 256^2599) with
    | none => rw [e] at h; cases h
    | some ys =>
      rw [e,Option.map_some,Option.some.injEq] at h
      subst f
      have hv : readLE bs % 256^2599 < lowRad.prod := by
        rw [lowSize]; exact Nat.mod_lt _ (by positivity)
      have ve : encode tail ys = readLE bs / 256^2599 ∧ valid tail ys = true := by
        unfold decodeChecked at e
        split at e
        · rename_i hlt
          cases e
          exact ⟨encode_decode hlt,valid_decode hlt⟩
        · cases e
      obtain ⟨enc,vy⟩ := ve
      obtain ⟨g,lo,hi⟩ := restore_valid (valid_decode hv) vy
      refine ⟨g,?_⟩
      rw [pack,lo,hi,enc,encode_decode hv,Nat.mod_add_div,← size,bytes_read]
  · cases h

theorem path_encode (a b : Bool) {xs : List ℕ} (h : valid (path a b) xs = true) :
    encode (path a b) xs < 2^4114 ∧ decode (path a b) (encode (path a b) xs) = xs :=
  ⟨by rw [← (all_shapes a b).2.2]; exact encode_lt h,decode_encode h⟩

theorem path_decode (a b : Bool) {v : ℕ} (h : v < 2^4114) :
    valid (path a b) (decode (path a b) v) = true ∧
    encode (path a b) (decode (path a b) v) = v := by
  rw [← (all_shapes a b).2.2] at h
  exact ⟨valid_decode h,encode_decode h⟩

theorem reject_iff (bs : List (Fin 256)) :
    unpack bs = none ↔ bs.length ≠ 2755 ∨ tail.prod ≤ readLE bs / 256^2599 := by
  unfold unpack
  by_cases h : bs.length = 2755 <;> simp [h,decodeChecked]

theorem top_exact (s y u x : ℕ) :
    checkedJoin s y u = some x ↔ x < radix ∧ x%524288 = y%524288 ∧
      x/524288/5 = u ∧ residue x y = s%5 := by
  refine ⟨accepted,?_⟩
  rintro ⟨hx,hl,rfl,hr⟩
  unfold checkedJoin
  rw [Bucket.recover s y x hl hr]
  exact if_pos hx

theorem top_inverse {s y q z x : ℕ} (hz : z < T_MSG)
    (h : checkedJoin s y (q*T_MSG+z) = some x) :
    x/524288/5/T_MSG = q ∧ x/524288/5%T_MSG = z ∧ x < radix := by
  obtain ⟨hx,_,hu,_⟩ := accepted h
  rw [hu]
  unfold T_MSG at *
  omega

def leafRad := 131*2^119
def carryRad (i : ℕ) := if i % 2 = 0 then 79 else 78

theorem leaf_radix (i : Fin 4) :
    0 < CT i ∧ leafRad ≤ carryRad i * 2^104 * CT i ∧
    lowFields[135+i.val]? = some (2^104) ∧ highFields[6+i.val]? = some (carryRad i) := by
  fin_cases i <;> decide +kernel

def leaf (i : Fin 4) (q c : ℕ) :=
  if q * CT i + c < leafRad then some (q * CT i + c) else none

theorem leaf_forward (i : Fin 4) {x : ℕ} (hx : x < leafRad) :
    x / CT i < carryRad i * 2^104 ∧ leaf i (x / CT i) (x % CT i) = some x := by
  have p := leaf_radix i
  refine ⟨(Nat.div_lt_iff_lt_mul p.1).mpr (hx.trans_le p.2.1),?_⟩
  rw [leaf, Nat.div_add_mod' x (CT i), if_pos hx]

theorem leaf_reverse (i : Fin 4) {q c x : ℕ} (hc : c < CT i)
    (h : leaf i q c = some x) :
    x < leafRad ∧ x / CT i = q ∧ x % CT i = c := by
  unfold leaf at h
  split at h
  · cases h
    rw [Nat.mul_comm q, Nat.add_comm _ c, Nat.add_mul_div_left _ _ (leaf_radix i).1,
      Nat.div_eq_of_lt hc,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    exact ⟨by rw [Nat.mul_comm (CT i) q];omega,rfl,rfl⟩
  · contradiction

theorem chain_offsets (i : Fin 133) :
    lowFields[i.val]? = some (2^120) ∧
    highFields[11+i.val]? = some (if i.val = 0 then 135 else 131) := by
  revert i; decide +kernel

theorem chain_split (r x : ℕ) (h : x < r * 2^121) :
    x / 2^121 < r ∧
    x % 2^120 + 2^120 * (x / 2^120 % 2) + 2^121 * (x / 2^121) = x := by omega

theorem chain_join {a b c r : ℕ} (ha : a < 2^120) (hb : b < 2) (hc : c < r) :
    let x := a + 2^120*b + 2^121*c
    x < r * 2^121 ∧ x % 2^120 = a ∧ x / 2^120 % 2 = b ∧ x / 2^121 = c := by
  dsimp; omega

#print axioms forward
#print axioms reverse
#print axioms top_exact
#print axioms all_shapes

theorem layout :
    lowFields[133]? = some (2^4114) ∧ lowFields[134]? = some 4 ∧
    lowFields[139]? = some (2^80) ∧ lowFields[140]? = some (2^128) ∧
    highFields.take 6 = [10,9,10,12,422,509] ∧ highFields[10]? = some 8 ∧
    highFields.drop 144 = List.replicate 36 131 ∧
    (lowRad.take 135).prod = 2^20078 ∧ (lowRad.take 136).prod = 2^20080 ∧
    (lowRad.take 140).prod = 2^20496 ∧ (lowRad.take 142).prod = 2^20664 :=
  by decide +kernel

theorem top_forward {f : Fields} (g : Good f) {x y : ℕ} (h : ℕ)
    (hx : x < radix) (hy : y < radix) (low : x%524288 = y%524288) :
    let s := residue x y + 5*(h%(2^128/5))
    let recd := insertTop f x
    (pack recd).length = 2755 ∧ unpack (pack recd) = some recd ∧
    readTop (pack recd) s y (x/524288/5%T_MSG) = some x :=
  write_read f g.1 g.2.1 g.2.2 x y h hx hy low

theorem valid_index {rs xs : List ℕ} {i r x : ℕ} (v : valid rs xs = true)
    (hr : rs[i]? = some r) (hx : xs[i]? = some x) : x < r := by
  induction i generalizing rs xs with
  | zero =>
    cases rs <;> cases xs <;> simp_all [valid]
  | succ i ih =>
    cases rs with
    | nil => simp at hr
    | cons a rs =>
      cases xs with
      | nil => simp at hx
      | cons b xs => exact ih (valid_cons.mp v).2 (by simpa using hr) (by simpa using hx)

set_option maxHeartbeats 100000 in
theorem top_reverse {bs : List (Fin 256)} {s y z x : ℕ} (h : readTop bs s y z = some x) :
    ∃ f : Fields, Good f ∧ pack f = bs ∧ hasTop f (x / 524288 / 5 / T_MSG) ∧
      x < radix ∧ y < radix ∧ s < 2^128 ∧ z = x / 524288 / 5 % T_MSG ∧
      x%524288 = y%524288 ∧ residue x y = s%5 := by
  unfold readTop at h
  cases he : unpack bs with
  | none => simp [he] at h
  | some f =>
    cases hl : f.low[139]? with
    | none => simp [he,hl] at h
    | some lo =>
      cases hh : f.high[5]? with
      | none => simp [he,hl,hh] at h
      | some hi =>
        simp [he,hl,hh] at h
        obtain ⟨p,h⟩ := h
        rw [show (1208925819614629174706176 : ℕ) = 2^80 by decide +kernel] at h
        obtain ⟨g,e⟩ := reverse he
        have l := valid_index g.2.1 layout.2.2.1 hl
        obtain ⟨q,d,hx⟩ := top_inverse p.1 h
        obtain ⟨_,low,_,r⟩ := accepted h
        refine ⟨f,g,e,?_,hx,p.2.2,p.2.1,d.symm,low,r⟩
        unfold hasTop
        rw [q,hl,hh,Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt l,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
        exact ⟨rfl,rfl⟩

#print axioms top_forward
#print axioms top_reverse
end Alias29.Wire
end
section
namespace Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Search

structure Attempt where
  chains : Chains
  stop : State → Bool
  fuel : ℕ
def Attempt.final (t : Attempt) := t.chains.run t.stop t.fuel

structure Winner extends Attempt where
  clean : chains.Clean toAttempt.final
  selected : Half × Half
  win : Event.offer selected ∈ toAttempt.final.history

def Winner.accepted (t : Winner) := t.chains.accept t.toAttempt.final
  (t.chains.run_valid t.stop t.fuel) t.clean t.selected t.win
theorem Winner.valid (t : Winner) : t.toAttempt.final.Valid :=
  t.chains.run_valid t.stop t.fuel

end Search
open Search
namespace Layout
variable {K : Type} (w : Layout K)
def down : List (Fin 7) := (List.finRange 7).reverse

def expand (k : K) : Event → List (Read Half)
  | .extend b c i => w.read (.nonce k b c i) :: down.map (fun d => w.read (.q k b c d i))
  | .consume b p => w.read (.pair k b p) :: down.map (fun d => w.read (.h k b d p))
  | .offer p => [.owner (w.pos k) (w.owner k) p.1 p.2]

def issued (k : K) (s : State) := s.history.flatMap (w.expand k)
def ownerOf : Output K → K
  | .nonce k .. | .q k .. | .h k .. | .pair k .. => k

variable (t : K → Winner)
def accepted (k : K) := (t k).accepted
def batch (k : K) := w.issued k (t k).toAttempt.final

theorem covers_batch {o : Output K} (h : examined (accepted t) o) :
    w.read o ∈ w.batch t (ownerOf o) := by
  apply List.mem_flatMap.mpr
  cases o with
  | nonce k b c i =>
    exact ⟨.extend b c i, ((t k).valid.ext b c i).mpr h, List.mem_cons_self⟩
  | q k b c d i =>
    exact ⟨.extend b c i, ((t k).valid.ext b c i).mpr h,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,by simp [down],rfl⟩)⟩
  | pair k b p =>
    exact ⟨.consume b p, ((t k).valid.mid b p).mpr h,List.mem_cons_self⟩
  | h k b d p =>
    exact ⟨.consume b p, ((t k).valid.mid b p).mpr h,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,by simp [down],rfl⟩)⟩

theorem valid_batch {k : K} {r} (hr : r ∈ w.batch t k) :
    w.legitimate (accepted t) r := by
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
  cases e with
  | extend b c i =>
    have hm := ((t k).valid.ext b c i).mp he
    rcases List.mem_cons.mp hr with rfl | hn
    · exact .inl ⟨.nonce k b c i,hm,rfl⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hn
    exact .inl ⟨.q k b c d i,hm,rfl⟩
  | consume b p =>
    have hm := ((t k).valid.mid b p).mp he
    rcases List.mem_cons.mp hr with rfl | hn
    · exact .inl ⟨.pair k b p,hm,rfl⟩
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hn
    exact .inl ⟨.h k b d p,hm,rfl⟩
  | offer p =>
    have e : r = .owner (w.pos k) (w.owner k) p.1 p.2 := List.mem_singleton.mp hr
    subst r
    exact .inr (fun _ => by simp [ownerSlot])

/-- Stopped or failed owners are disjoint from the successful owner slots.
Their terminal event may include a duplicate or a partially read chain. -/
structure Stopped (w : Layout K) where
  pos : Position
  i : Fin 64
  other : ∀ k, (pos,i.val) ≠ (w.pos k,(w.owner k).val)
  attempt : Attempt
  count : ℕ

def Stopped.layout (f : Stopped w) : Layout Unit :=
  ⟨fun _ => f.pos,fun _ => f.i,fun _ _ _ _ => Subsingleton.elim _ _⟩

def Stopped.reads (f : Stopped w) :=
  ((f.layout w).issued () f.attempt.final).take f.count

theorem valid_stopped (f : Stopped w) {r} (hr : r ∈ f.reads w) :
    w.legitimate (accepted t) r := by
  right
  intro k bad
  have no (o : Output Unit) : r = (f.layout w).read o → False := by
    intro eq
    obtain ⟨i,hi⟩ := (f.layout w).belongs o
    exact f.other k (Option.some.inj (hi.symm.trans ((congrArg ownerSlot eq.symm).trans bad)))
  obtain ⟨e,_,hr'⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hr)
  cases e with
  | extend b c i =>
    rcases List.mem_cons.mp hr' with e | hn
    · exact no _ e
    obtain ⟨d,_,e⟩ := List.mem_map.mp hn
    exact no _ e.symm
  | consume b p =>
    rcases List.mem_cons.mp hr' with e | hn
    · exact no _ e
    obtain ⟨d,_,e⟩ := List.mem_map.mp hn
    exact no _ e.symm
  | offer p =>
    rw [List.mem_singleton.mp hr'] at bad
    contradiction


variable [Fintype K]
open Finset
def script (again : List K) (loss : List (Stopped w)) :=
  ((univ.toList ++ again).flatMap (w.batch t)) ++ loss.flatMap (fun f => f.reads w)

theorem valid_script (again loss) {r} (hr : r ∈ w.script t again loss) :
    w.legitimate (accepted t) r := by
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp h
    exact w.valid_batch t hm
  · obtain ⟨f,_,hm⟩ := List.mem_flatMap.mp h
    exact w.valid_stopped t f hm

theorem covers_script (again loss) (o : Output K) (ho : examined (accepted t) o) :
    w.read o ∈ w.script t again loss := by
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨ownerOf o,List.mem_append_left _ (by simp),w.covers_batch t ho⟩)

structure Schedule (w : Layout K) (t : K → Winner) where
  again : List K
  loss : List (Stopped w)
  reads : List (Read Half)
  order : reads.Perm (w.script t again loss)

def straight (again : List K := []) (loss : List (Stopped w) := []) : Schedule w t :=
  ⟨again,loss,w.script t again loss,.refl _⟩

abbrev Tape := List (Read Half)
def playback : Control (Read Half) Tape where
  next := List.head?
  advance s _ _ _ := s.tail

theorem playback_eq (key : Read Half → ℕ) (v : Read Half → Option Label)
    (rs log : Tape) : asked playback key v rs.length rs log = rs := by
  induction rs generalizing log with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons,asked,playback,List.head?_cons,List.tail_cons]
    exact congrArg (List.cons i) (ih _)

namespace Schedule
variable {w t} (s : Schedule w t)
  (base : Base) (fallback : Field → Half → Label) (fixed : Read Half → Label)

def setup : Setup K Tape where
  base _ := base
  fallback := fallback
  fixed := fixed
  ctrl := playback
  start := s.reads
  fuel := s.reads.length
  accept _ := True

theorem eq (x) :
    w.requests (accepted t) (s.setup base fallback fixed) x = s.reads :=
  playback_eq _ _ s.reads []

theorem valid (x) (r) (hr : r ∈ w.requests (accepted t) (s.setup base fallback fixed) x) :
    w.legitimate (accepted t) r := by
  rw [s.eq] at hr
  exact w.valid_script t _ _ (s.order.mem_iff.mp hr)

theorem covers (x) (p) (hp : examined (accepted t) p) :
    w.read p ∈ w.requests (accepted t) (s.setup base fallback fixed) x := by
  rw [s.eq]
  exact s.order.mem_iff.mpr (w.covers_script t _ _ p hp)

variable [DecidableEq K]
def slice :=
  w.ownerSlice (accepted t) (s.setup base fallback fixed) (w.covered _ _
    (s.valid base fallback fixed _) (s.covers base fallback fixed _))

theorem law {x : K × Coord → Label}
    (hx : x ∈ box (w.build (accepted t) (s.setup base fallback fixed)).excluded) :
    let z := s.slice base fallback fixed
    Slice.prob (z.cells x) / Slice.prob ((box z.t.excluded).biUnion z.cells) =
      ∏ j, mass (x j) / norm (z.t.excluded j) := by
  exact w.requested_law (accepted t) (s.setup base fallback fixed) (fun _ _ => rfl)
    (s.valid base fallback fixed _) (s.covers base fallback fixed _) hx

#print axioms law
end Schedule
end Layout
end
end Uniform2754.Menu.Transport.QueueSite
end
section
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {K S : Type} (a : K → Accepted) (x : K × Coord → Label)

def changed : Output K → Label
  | .nonce k b c i => Site.rename (pick (pick (a k).chosen b) c)
      (x (k,.inl (b,c,7))) ((a k).quarters b c).first i
  | .q k b c d i => Site.rename (pick (pick (a k).chosen b) c)
      (x (k,.inl (b,c,⟨d.val,by omega⟩))) (((a k).quarters b c).atDegree d.val) i
  | .pair k b p => Site.rename (pick (a k).chosen b)
      (x (k,.inr (b,6))) ((a k).halves b).first p
  | .h k b d p => if h : 0 < d.val then Site.rename (pick (a k).chosen b)
      (x (k,.inr (b,⟨d.val-1,by omega⟩))) (((a k).halves b).atDegree d.val) p
    else ((a k).halves b).atDegree 0 p

theorem change_chosen (j) : changed a x (chosen a j) = x j := by
  rcases j with ⟨k,⟨b,c,d⟩ | ⟨b,d⟩⟩
  · simp only [chosen]
    split
    · simp [changed,Site.rename]
    · have : d = 7 := Fin.ext (by simp; omega)
      subst d; simp [changed,Site.rename]
  · simp only [chosen]
    split
    · simp [changed,Site.rename]
    · have : d = 6 := Fin.ext (by simp; omega)
      subst d; simp [changed,Site.rename]

theorem change_other (o : Output K) (h : ∀ j, chosen a j ≠ o) :
    changed a x o = saved a o := by
  cases o with
  | nonce k b c i =>
    specialize h (k,.inl (b,c,7))
    simp [chosen] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | q k b c d i =>
    specialize h (k,.inl (b,c,⟨d.val,by omega⟩))
    simp [chosen,d.isLt] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | pair k b p =>
    specialize h (k,.inr (b,6))
    simp [chosen] at h
    simp [changed,saved,Site.rename,Ne.symm h]
  | h k b d p =>
    by_cases hd : 0 < d.val
    · specialize h (k,.inr (b,⟨d.val-1,by omega⟩))
      simp [chosen,Nat.sub_add_cancel hd,d.isLt] at h
      simp [changed,saved,Site.rename,hd,Ne.symm h]
    · have : d = 0 := Fin.ext (by simp; omega)
      subst d; rfl

variable [Fintype K] (w : Layout K) (u : Setup K S)
theorem changed_read {T U : Table} (ht : w.FromTable a u T)
    (orig : w.observes a u (original (w.build a u)) T) (obs : w.observes a u x U)
    {o : Output K} (ho : examined a o) (hr : w.read o ∈ w.logAt a u u.fixed) :
    w.reducedAt a u x U (w.read o) = changed a x o := by
  by_cases sel : ∃ j, chosen a j = o
  · obtain ⟨j,rfl⟩ := sel
    rw [change_chosen]
    exact obs.1 j
  · rw [change_other a x o (not_exists.mp sel),←w.saved_answer a u T ht ho]
    have hn : ∀ j, w.addr a j ≠ w.read o := fun j e => sel ⟨j,w.rinj e⟩
    have hd : w.read o ∈ w.domain a u := List.mem_toFinset.mpr
      ((w.ordinary_iff a _ _).mpr ⟨hr,hn⟩)
    have e := (obs.2 _ hd).trans (orig.2 _ hd).symm
    have hs : w.hidden a (w.read o) ≠ true := fun h => (not_exists.mpr hn) ((w.hidden_eq a _).mp h)
    simp only [output,if_neg hs] at e
    cases o <;> exact Option.some.inj e

#print axioms changed_read
end
end Uniform2754.Menu.Transport.QueueSite.Layout
end
section
namespace Alias29.PairLite
open FastRows

def series (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1+x*series x n

def summed (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  totalCost b fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else
      a * (calcTerm u b 0 n v R m x y z w * series (T*center b R x y z w) L:Nat)

def freeAt (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) :=
  let t := cap b+1
  radix b * calcTerm u b k n v R m t t t t

def gathered (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  if freeAt u b 0 n v R m=0 then 0 else (summed u b n v R T L m d).toNat

def quoted (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) (tag : Nat) :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => gathered u b n v R T L m d
  if i || a || c || r then (if tag=2 then g false + g true else 0)
  else if tag=0 then 8*g true else if tag=1 then 4*(g false-g true) else 0

def matrix (u b e l : Nat) (R T L : Nat) (i out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => quoted u b n R T L i a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
end Alias29.PairLite
end
section

namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
def forbidden (s : MachineState) (base key : Word) :=
  ((s.getMem (((key >>> (6 : Nat)) <<< (3 : Nat)) + base)) >>> (key.toNat % 64)) &&& 1
def slot (row raw : Word) :=
  (row <<< (9 : Nat)) ||| ((raw >>> (9 : Nat)) &&& 511)
def clearPair (s : MachineState) (row raw : Word) :=
  if forbidden s 393216 row != 0 then false else
  if forbidden s 397312 (slot row raw) == 0 then true else false
def hit (s : MachineState) (row raw mark : Word) :=
  if (row >>> (8 : Nat)) != 0 then
    if mark != s.getReg .x22 then false else clearPair s row raw
  else
    if mark != s.getReg .x23 then false else clearPair s row raw
def zone2 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 78720000 then hit s (312 + rv64_divu n 787200) raw mark
  else hit s (312 + rv64_divu (n - 78720000) 26496) raw mark
def zone1 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 8186880 then hit s (0 + rv64_divu n 26240) raw mark
  else zone2 s (n - 8186880) raw mark
def zone0 (s : MachineState) (n raw mark : Word) :=
  if BitVec.ult n 223142400 then hit s (0 + rv64_divu n 715200) raw mark
  else zone1 s (n - 223142400) raw mark
def index (u tab raw stride : Word) :=
  u + tab + ((raw >>> (18 : Nat)) &&& 127) + (((raw >>> (25 : Nat)) &&& 15)*stride)
def positioned (s : MachineState) (q v raw : Word) :=
  let u := rv64_remu (rv64_divu q (s.getReg .x24)) 29 * s.getReg .x25
  let addr := (rv64_remu v (s.getReg .x26) <<< (2 : Nat)) + s.getReg .x1
  let tab := (s.getWord32 addr).zeroExtend 64
  zone0 s (index u tab raw (s.getReg .x27)) raw (rv64_remu q (s.getReg .x24))
def gates (s : MachineState) (v w z raw : Word) :=
  let q := rv64_divu v (s.getReg .x14) * s.getReg .x16 + rv64_divu z (s.getReg .x15)
  if !BitVec.ult v (s.getReg .x3) then false else
  if !BitVec.ult w (s.getReg .x4) then false else
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v raw

def limb (s : MachineState) (off : Word) := s.getMem (s.getReg .x12 + off)
def markQ (s : MachineState) (v z : Word) :=
  rv64_divu v (s.getReg .x14) * s.getReg .x16 + rv64_divu z (s.getReg .x15)
def A1 (s : MachineState) :=
  gates s (limb s 8 >>> (14 : Nat)) (limb s 16 >>> (2 : Nat))
    (limb s 24 >>> (1 : Nat)) (s.getMem (s.getReg .x12))
def A2 (s : MachineState) :=
  let v := s.getReg .x6
  let w := limb s 16 >>> (2 : Nat)
  let z := limb s 24 >>> (1 : Nat)
  let q := markQ s v z
  if !BitVec.ult w (s.getReg .x4) then false else
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A3 (s : MachineState) :=
  let v := s.getReg .x6
  let z := limb s 24 >>> (1 : Nat)
  let q := markQ s v z
  if !BitVec.ult z (s.getReg .x13) then false else
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A4 (s : MachineState) :=
  let v := s.getReg .x6
  let q := markQ s v (s.getReg .x28)
  if !BitVec.ult q (s.getReg .x17) then false else positioned s q v (s.getMem (s.getReg .x12))
def A5 (s : MachineState) :=
  positioned s (s.getReg .x7) (s.getReg .x6) (s.getMem (s.getReg .x12))
def A6 (s : MachineState) :=
  let raw := s.getMem (s.getReg .x12)
  zone0 s (index (s.getReg .x28) ((s.getWord32 (s.getReg .x6)).zeroExtend 64) raw (s.getReg .x27)) raw (s.getReg .x11)
def A7 (s : MachineState) :=
  let raw := s.getMem (s.getReg .x12)
  zone0 s (index (s.getReg .x28) (s.getReg .x6) raw (s.getReg .x27)) raw (s.getReg .x11)
def A8 (s : MachineState) := zone1 s (s.getReg .x28 - s.getReg .x29) (s.getReg .x7) (s.getReg .x11)
def A9 (s : MachineState) := zone2 s (s.getReg .x28 - s.getReg .x29) (s.getReg .x7) (s.getReg .x11)
def A10 (s : MachineState) := hit s (312 + rv64_divu (s.getReg .x28 - s.getReg .x29) 26496) (s.getReg .x7) (s.getReg .x11)
def A11 (s : MachineState) := hit s (312 + rv64_divu (s.getReg .x28) 787200) (s.getReg .x7) (s.getReg .x11)
def A12 (s : MachineState) := hit s (0 + rv64_divu (s.getReg .x28) 26240) (s.getReg .x7) (s.getReg .x11)
def A13 (s : MachineState) := hit s (0 + rv64_divu (s.getReg .x28) 715200) (s.getReg .x7) (s.getReg .x11)
def A14 (s : MachineState) := hit s (s.getReg .x12 + rv64_divu (s.getReg .x28) (s.getReg .x6)) (s.getReg .x7) (s.getReg .x11)
def A15 (s : MachineState) := if s.getReg .x11 != s.getReg .x23 then false else clearPair s (s.getReg .x12) (s.getReg .x7)
def A16 (s : MachineState) := clearPair s (s.getReg .x12) (s.getReg .x7)
def A17 (s : MachineState) := if s.getReg .x11 != s.getReg .x22 then false else clearPair s (s.getReg .x12) (s.getReg .x7)
def A18 (s : MachineState) := clearPair s (s.getReg .x12) (s.getReg .x7)
def A19 (s : MachineState) := if forbidden s 397312 (slot (s.getReg .x12) (s.getReg .x7)) == 0 then true else false
def A20 (_ : MachineState) := false

theorem transition {x y : Bool} {p c d : Word} {test : Bool}
    (hp : p = if test then c else d) (hn : c ≠ d) (h : Bool)
    (he : h = if test then x else y) : (p = c → h = x) ∧ (p = d → h = y) := by
  rw [hp,he]
  split <;> simp_all [Ne.symm hn]
-- Generated transitions
theorem flow1 (s : MachineState) :
    ((b1.res.toState s).pc = 4932#64 → A1 s = A20 (b1.res.toState s)) ∧
    ((b1.res.toState s).pc = 4596#64 → A1 s = A2 (b1.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4596#64) (test:=_) rfl (by decide) _ rfl
theorem flow2 (s : MachineState) :
    ((b2.res.toState s).pc = 4932#64 → A2 s = A20 (b2.res.toState s)) ∧
    ((b2.res.toState s).pc = 4608#64 → A2 s = A3 (b2.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4608#64) (test:=_) rfl (by decide) _ rfl
theorem flow3 (s : MachineState) :
    ((b3.res.toState s).pc = 4932#64 → A3 s = A20 (b3.res.toState s)) ∧
    ((b3.res.toState s).pc = 4620#64 → A3 s = A4 (b3.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4620#64) (test:=_) rfl (by decide) _ rfl
theorem flow4 (s : MachineState) :
    ((b4.res.toState s).pc = 4932#64 → A4 s = A20 (b4.res.toState s)) ∧
    ((b4.res.toState s).pc = 4640#64 → A4 s = A5 (b4.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4640#64) (test:=_) rfl (by decide) _ rfl
theorem flow5 (s : MachineState) : A5 s = A6 (b5.res.toState s) := rfl
theorem flow6 (s : MachineState) : A6 s = A7 (load6 s) := rfl
theorem flow7 (s : MachineState) :
    ((b7.res.toState s).pc = 4808#64 → A7 s = A13 (b7.res.toState s)) ∧
    ((b7.res.toState s).pc = 4724#64 → A7 s = A8 (b7.res.toState s)) := by
  exact transition (c:=4808#64) (d:=4724#64) (test:=_) rfl (by decide) _ rfl
theorem flow8 (s : MachineState) :
    ((b8.res.toState s).pc = 4792#64 → A8 s = A12 (b8.res.toState s)) ∧
    ((b8.res.toState s).pc = 4740#64 → A8 s = A9 (b8.res.toState s)) := by
  exact transition (c:=4792#64) (d:=4740#64) (test:=_) rfl (by decide) _ rfl
theorem flow9 (s : MachineState) :
    ((b9.res.toState s).pc = 4776#64 → A9 s = A11 (b9.res.toState s)) ∧
    ((b9.res.toState s).pc = 4756#64 → A9 s = A10 (b9.res.toState s)) := by
  exact transition (c:=4776#64) (d:=4756#64) (test:=_) rfl (by decide) _ rfl
theorem flow10 (s : MachineState) : A10 s = A14 (b10.res.toState s) := rfl
theorem flow11 (s : MachineState) : A11 s = A14 (b11.res.toState s) := rfl
theorem flow12 (s : MachineState) : A12 s = A14 (b12.res.toState s) := rfl
theorem flow13 (s : MachineState) : A13 s = A14 (b13.res.toState s) := rfl
theorem flow14 (s : MachineState) :
    ((b14.res.toState s).pc = 4848#64 → A14 s = A17 (b14.res.toState s)) ∧
    ((b14.res.toState s).pc = 4840#64 → A14 s = A15 (b14.res.toState s)) := by
  exact transition (c:=4848#64) (d:=4840#64) (test:=_) rfl (by decide) _ rfl
theorem flow15 (s : MachineState) :
    ((b15.res.toState s).pc = 4932#64 → A15 s = A20 (b15.res.toState s)) ∧
    ((b15.res.toState s).pc = 4844#64 → A15 s = A16 (b15.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4844#64) (test:=_) rfl (by decide) _ rfl
theorem flow16 (s : MachineState) : A16 s = A18 (b16.res.toState s) := rfl
theorem flow17 (s : MachineState) :
    ((b17.res.toState s).pc = 4932#64 → A17 s = A20 (b17.res.toState s)) ∧
    ((b17.res.toState s).pc = 4852#64 → A17 s = A18 (b17.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4852#64) (test:=_) rfl (by decide) _ rfl
theorem flow18 (s : MachineState) :
    ((b18.res.toState s).pc = 4932#64 → A18 s = A20 (b18.res.toState s)) ∧
    ((b18.res.toState s).pc = 4884#64 → A18 s = A19 (b18.res.toState s)) := by
  exact transition (c:=4932#64) (d:=4884#64) (test:=_) rfl (by decide) _ rfl
theorem flow19 (s : MachineState) :
    ((b19.res.toState s).pc = 4948#64 → A19 s = true) ∧
    ((b19.res.toState s).pc = 4932#64 → A19 s = A20 (b19.res.toState s)) := by
  exact transition (c:=4948#64) (d:=4932#64) (test:=_) rfl (by decide) _ rfl
end Alias29.Images.Hot
end
section
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
  (x : K × Coord → Label) (U : Table)

def Reads : Prop := ∀ o, examined a o → w.reducedAt a u x U (w.read o) = changed a x o

private theorem steps_at {A : Type} (t : Chain A) (i : A) (v : Fin 8 → Label)
    (start : t.first i = v 7)
    (next : ∀ d : Fin 7, t.step d.val (v ⟨d.val+1,by omega⟩) = v ⟨d.val,by omega⟩)
    (d : Fin 8) : t.atDegree d.val i = v d := by
  suffices h : ∀ n : ℕ, ∀ j : Fin 8, 7 - j.val = n → t.atDegree j.val i = v j from h _ d rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have : j = 7 := Fin.ext (by simp; omega)
    subst j
    exact start
  | succ n ih =>
    intro j hj
    rw [Chain.chain _ _ (by omega)]
    have e := ih ⟨j.val+1,by omega⟩ (by simp; omega)
    exact (congrArg (t.step j.val) e).trans (next ⟨j.val,by omega⟩)

theorem transformed_q (reads : w.Reads a u x U) (k : K) (b c : Bool)
    (i : Quarter) (hi : i ∈ side ((a k).low b) c) (d : Fin 8) :
    (w.qchain U (u.base x) k b c).atDegree d.val i =
      value x (quarter a k b c d) (tok i) := by
  refine steps_at _ i (fun j => value x (quarter a k b c j) (tok i)) ?_ ?_ d
  · rw [quarter_val _ _ _ _ _ _ hi]
    exact reads (.nonce k b c i) hi
  · intro j
    have e := reads (.q k b c j i) hi
    change raw U (Wire.unary (w.pos k) 1 (w.qi k b c) j
      (encode (w.operand a u x (.step (w.pos k) 1 (w.qi k b c) j) (tok i)))) = _ at e
    rw [q_input] at e
    rw [quarter_val _ _ _ _ _ ⟨j.val,by omega⟩ hi]
    simp only [qchain,steps,dif_pos j.isLt]
    exact e

def halfAt (k : K) (b : Bool) (p : Half) (d : Fin 8) :=
  if h : 0 < d.val then value x (half a k b ⟨d.val-1,by omega⟩) p
  else ((a k).halves b).atDegree 0 p

theorem transformed_h (reads : w.Reads a u x U) (k : K) (b : Bool)
    (p : Half) (hp : p ∈ ((a k).low b).examined) (d : Fin 8) :
    (w.hchain U (u.base x) k b).atDegree d.val p = halfAt a x k b p d := by
  refine steps_at _ p (halfAt a x k b p) ?_ ?_ d
  · have e := reads (.pair k b p) hp
    change raw U (Wire.half (w.pos k) (w.hi k b)
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) false) (tok p.1)))
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) true) (tok p.2)))) = _ at e
    rw [c_input,c_input] at e
    have l : p.1 ∈ side ((a k).low b) false := (a k).quarter_mem hp false
    have r : p.2 ∈ side ((a k).low b) true := (a k).quarter_mem hp true
    rw [←w.transformed_q a u x U reads k b false p.1 l 0,
      ←w.transformed_q a u x U reads k b true p.2 r 0] at e
    change _ = value x (half a k b 6) p
    rw [half_val _ _ _ _ _ hp]
    exact e
  · intro j
    have e := reads (.h k b j p) hp
    change raw U (Wire.unary (w.pos k) 0 (w.hu k b) j
      (encode (w.operand a u x (.step (w.pos k) 0 (w.hu k b) j) p))) = _ at e
    rw [h_input] at e
    simp only [hchain,steps,dif_pos j.isLt,halfAt,Nat.zero_lt_succ,dif_pos,
      Nat.add_sub_cancel,Fin.eta]
    rw [e,changed]
    split
    · rename_i h
      rw [half_val _ _ _ _ _ hp]
      simp [Nat.sub_add_cancel h]
    · rfl

#print axioms transformed_h
end
end Uniform2754.Menu.Transport.QueueSite.Layout
end
section
namespace Alias29.PairLite
def get (u b e l : Nat) (i o : Bool) (a : Nat) :=
  matrix u b e l (2^160) (2^1120) (6-e-l) i o a
def trio (p q r : Nat) (a : Nat) := if a=0 then p else if a=1 then q else r
def agrees (u b e l : Nat) (i o : Bool) (f : Nat → Nat) :=
  get u b e l i o 0 = f 0 ∧ get u b e l i o 1 = f 1 ∧ get u b e l i o 2 = f 2
instance (u b e l : Nat) (i o : Bool) (f : Nat → Nat) : Decidable (agrees u b e l i o f) := by
  unfold agrees;infer_instance
end Alias29.PairLite
end
section
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
set_option maxRecDepth 6000

variable {K : Type} (w : Layout K) (T : Table) (base : Base)

def chains (k : K) : Chains where
  q := w.qchain T base k
  h := w.hchain T base k

/-- External limits and the stopping rule are attached to a single owner.
The choice must have actually been offered in that run. -/
structure Policy where
  stop : State → Bool
  fuel : ℕ
  choose : State → Half × Half

variable (p : K → Policy)
def trial (k : K) : Attempt :=
  ⟨w.chains T base k,(p k).stop,(p k).fuel⟩

structure Won : Prop where
  clean : ∀ k, (w.chains T base k).Clean (w.trial T base p k).final
  offered : ∀ k, Event.offer ((p k).choose (w.trial T base p k).final) ∈
    (w.trial T base p k).final.history

def winners (h : w.Won T base p) (k : K) : Winner where
  toAttempt := w.trial T base p k
  clean := h.clean k
  selected := (p k).choose (w.trial T base p k).final
  win := h.offered k

variable [Fintype K]
  (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
  (fallback : Field → Half → Label)

theorem concrete (f : Read Half → Label) :
    w.FromTable (accepted (w.winners T base p h)) (s.setup base fallback f) T :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

def answers :=
  w.answer (accepted (w.winners T base p h)) (s.setup base fallback (fun _ => (0,0))) T

variable [DecidableEq K]
def reference :=
  s.slice base fallback (w.answers T base p h s fallback)

theorem included :
    let z := w.reference T base p h s fallback
    T ∈ z.cells z.anchor := by
  intro z
  let a := accepted (w.winners T base p h)
  let f := w.answers T base p h s fallback
  let u := s.setup base fallback f
  let cover := w.covered a u (s.valid base fallback f _) (s.covers base fallback f _)
  change T ∈ (w.ownerSlice a u cover).cells (original (w.build a u))
  rw [w.original_iff a u T (w.concrete T base p h s fallback f) cover]
  exact fun _ _ => rfl

theorem search_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded) :
    let z := w.reference T base p h s fallback
    Slice.prob (z.cells x) / Slice.prob ((box z.t.excluded).biUnion z.cells) =
      ∏ j, mass (x j) / norm (z.t.excluded j) := by
  intro z
  exact s.law base fallback (w.answers T base p h s fallback) hx

#print axioms included
#print axioms search_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
end
