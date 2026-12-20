import Uniform2754LatePrefixSamePick
import Uniform2754LatePrefixCoherent

/-! Use one refined product frame for each realized choice. The
representative supplies its trace prefix and the new account balance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

theorem pick_refines (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (eq : v.pick k t = w.pick k t) (h : Legal k v.x v.y v.tr) (g : Legal k w.x w.y w.tr) :
    Refines k t u w v := by
  refine ⟨⟨hv.2.1,pick_target eq⟩,?_,?_⟩
  · intro i
    unfold Sample.cut
    have old := hv.2.2.1 i
    split
    · rename_i hit
      rcases mem_union.mp hit with m|m
      · exact ⟨⟨old,(z.localFacts w hw).fixed.lane i m _ old⟩,pick_busy z hw hv eq m⟩
      · obtain ⟨site,bit⟩ := pick_direct z hw hv eq h g m
        exact ⟨⟨old,site⟩,bit⟩
    split
    · rename_i hit
      exact ⟨old,pick_pending z hw hv eq h g hit⟩
    · exact old
  · intro i hi
    by_cases lt : i.val < t
    · exact hits_agree hw hv _ lt
    have e : t = i.val := by omega
    subst t
    simpa [atTime,i.isLt] using (pick_action eq).symm

def resetAt (k : Fin 3) (t : ℕ) (u : Frame n j) := u.state.reset (rowFor k n j) t

def nextDiscount (k : Fin 3) (t : ℕ) (u : Frame n j) (D : Finset (Fin n)) (w : Sample n j) :=
  D ∪ waived k w.x w.y w.tr t (rebate (rowFor k n j) t (resetAt k t u))

def nextMarks (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l : List (Fin n)) (w : Sample n j) :=
  splitAt μ (survivors k w.x w.y w.tr t) l u.state.marks

def nextRank (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (p : ℚ) (l : List (Fin n)) (w : Sample n j) :=
  p * multiplier rankPrice (rowFor k n j) t (resetAt k t u)
    (nextMarks k t u μ l w) (physicalMove k w.x w.y w.tr t)

def nextMask (k : Fin 3) (t : ℕ) (μ : Fin n → ℕ) (w : Sample n j) :=
  advanceMask (rowFor k n j) t ((calendar k w.x w.y w.tr).helpers t) μ

def childFrame (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (p : ℚ) (D : Finset (Fin n)) (l : List (Fin n)) (w : Sample n j) : Frame n j :=
  ⟨w.tr,w.targetCut t u.P,w.cut k t u.H,
    target (rowFor k n j) t (resetAt k t u) (nextMarks k t u μ l w)
      (physicalMove k w.x w.y w.tr t),
    nextRank k t u μ p l w * ∏ i, (owed k w.x w.y w.tr (t+1) (nextDiscount k t u D w) i : ℚ)⟩

theorem child_hit :
    v.hit q (t+1) (childFrame k t u μ p D l w) ↔ 0 < q v.tr v.x v.y ∧ Refines k t u w v :=
  ⟨fun hv => ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2⟩,fun ⟨pos,e⟩ => ⟨pos,e.target,e.lanes,e.trace⟩⟩

theorem nextRank_nn (nn : 0 ≤ p) : 0 ≤ nextRank k t u μ p l w := by
  apply mul_nonneg nn
  unfold multiplier
  dsimp only
  split <;> positivity

theorem nextDiscount_ok (z : LocalFacts k t u μ p D w) (g : Legal k w.x w.y w.tr) (le : t ≤ j) :
    Discounts k w.x w.y w.tr (t+1) (nextDiscount k t u D w) :=
  z.disc.next g (Signals.reset z.flags) le

#print axioms nextDiscount_ok
#print axioms pick_refines
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
