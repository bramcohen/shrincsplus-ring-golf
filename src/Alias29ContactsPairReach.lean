import Alias29ContactsPairBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
section
variable {H : Type} {b : ℕ} {g : H → Status} {r : H → Choice}
def ageAt (b : ℕ) : Status → ℕ
  | .centered => 0
  | .pending => 4
  | .released a _ _ _ => min 4 (b-a)
def badge : Status → ℕ
  | .released _ _ rad mark => premium rad mark
  | _ => 1
def Legal (b : ℕ) (s : Status) :=
  match s with
  | .released a _ rad _ => a<b ∧ (rad=1 ∨ rad=2 ∨ rad=4)
  | _ => True
def Restrict (b : ℕ) (g : H → Status) :=
  (∀ j, Legal b (g j)) ∧
  ∀ j k, ageAt b (g j) < 4 → ageAt b (g j) = ageAt b (g k) →
    badge (g j) ≠ 1 → badge (g j) = badge (g k) → j=k

theorem legalAge {s : Status} (h : Legal b s) :
    (ageAt b s=0 ↔ s.live=true) ∧ (badge s=1 ∨ badge s=2 ∨ badge s=4) := by
  cases s with
  | released a i rad d =>
    simp only [ageAt,badge,premium,Legal,Status.live] at *
    split <;> simp <;> omega
  | _ => simp [badge,ageAt,Status.live]

theorem legalAfter {s : Status} (h : Legal b s) (y : Choice) (t : Bool) :
    Legal (b+1) (s.after b y t) := by
  rw [Status.after]
  split_ifs
  · cases s <;> simp [Legal] at *;omega
  · trivial
  exact ⟨by omega,(allPaid y).1⟩

theorem newAge {s : Status} {y : Choice} (h : Legal b s)
    (v : y.shape=.dark → s.live=false) (t : Bool) :
    ageAt (b+1) (s.after b y t) =
      if y.shape=.dark then min 4 (ageAt b s+1)
      else if (y.shape.atSlot 3).live then 0 else 1 := by
  rw [Status.after]
  split_ifs
  · rename_i e
    have := v e
    cases s <;> simp [ageAt,Status.live,Legal] at *;omega
  · rfl
  simp [ageAt]

theorem uniqueTag (h : ∀ j k, four r j → four r k → j=k)
    (j k : H) (v : premium (r j).radius (defer r j) ≠ 1)
    (t : premium (r j).radius (defer r j)=premium (r k).radius (defer r k)) : j=k := by
  have p : defer r j=true := by by_contra z;simp [premium,z] at v
  have q : defer r k=true := by by_contra z;apply v;rw [t];simp [premium,z]
  simp only [premium,p,q,if_true] at t
  rcases of_decide_eq_true p with a|a <;> rcases of_decide_eq_true q with c|c
  · exact h _ _ a c
  · have := a.1;have := isTwo r _ c;omega
  · have := c.1;have := isTwo r _ a;omega
  exact uniqueTwo r j k a c

theorem noIdle {s : Status} {u : ℕ} {f : Fin 4 → Bool} {l : Role} {y : Choice}
    (h : y ∈ offers s u b f l) (m : y.shape=.dark) : s.live=false := by
  by_contra n
  have v := Bool.eq_true_of_not_eq_false n
  cases l with
  | some x => simp [offers,v] at h
  | none =>
    simp [offers,menu,v,rootRuns] at h
    obtain ⟨i,_,rfl⟩ := h
    contradiction

theorem persist (h : Restrict b g) (u : ∀ j k, four r j → four r k → j=k)
    (l : ∀ j, (r j).shape=.dark → (g j).live=false) :
    Restrict (b+1) (afterwards b g defer r) := by
  refine ⟨fun j => legalAfter (h.1 j) _ _,?_⟩
  intro j k e q m n
  simp only [afterwards,newAge (h.1 _) (l _)] at e q
  simp only [afterwards,Status.after] at m n
  have v (i) (x : (r i).shape=.dark) : 0 < ageAt b (g i) := by
    have v := (legalAge (h.1 i)).1
    have := l i x
    exact Nat.pos_of_ne_zero (fun d => Bool.false_ne_true (this.symm.trans (v.mp d)))
  by_cases a : (r j).shape=.dark <;> by_cases c : (r k).shape=.dark <;>
    by_cases d : ((r j).shape.atSlot 3).live=true <;> by_cases t : ((r k).shape.atSlot 3).live=true <;>
    simp only [a,c,d,t,if_true,if_false,Bool.false_eq_true] at e q m n <;> first
    | exact uniqueTag u j k m n
    | exact h.2 j k (by omega) (by omega) m n
    | exact (m rfl).elim
    | have := v j (by assumption);omega
    | have := v k (by assumption);omega
    | omega
#print axioms persist
end

variable {H : Type} [Fintype H] [DecidableEq H]
theorem reachable (u b : ℕ) (x : Bits 4) (i j : Bool) (g : H → Status)
    (h : Restrict b g) {F G : Local H}
    (p : ∀ i j k, Restrict (b+1) k → F i j k ≤ G i j k) :
    linear u b x defer F i j g ≤ linear u b x defer G i j g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  have o := persist h (onlyFour y) (fun t => noIdle (y:=picked y t) (s:=g t)
    (u:=u) (f:=stencil b x) (l:=role l t) (List.get_mem ..))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _ o) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)

structure Rows (u : ℕ) (Q : Quotes H) : Prop where
  exit : ∀ i j g, Restrict 11 g → average finalFee i j g ≤ Q 11 i j g
  step : ∀ b, b<11 → ∀ i j g, Restrict b g →
      avg (fun f => linear u b f defer (Q (b+1)) i j g) ≤ Q b i j g

theorem replay (u : ℕ) (Q : Quotes H) (t : Rows u Q) (n : ℕ) (hn : n≤11)
    (i j : Bool) (g : H → Status) (h : Restrict (11-n) g) :
    expected u defer finalFee n i j g ≤ Q (11-n) i j g := by
  induction n generalizing i j g with
  | zero => rw [expectedZero];exact t.exit _ _ _ h
  | succ n ih =>
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans _ (t.step _ (by omega) i j g h)
    apply avgMono
    intro f
    apply reachable _ _ _ _ _ _ h
    rw [show 11-(n+1)+1=11-n by omega]
    exact ih (by omega)

def exactFee (u : ℕ) : Quotes H := fun b => expected u defer finalFee (11-b)

theorem exactProof (u : ℕ) : Proof u defer finalFee (H:=H) (exactFee u) := by
  refine ⟨finiteGuard _ _ safeDefer,?_,?_⟩
  · intro i j g
    simp [exactFee,expectedZero]
  intro b hb i j g
  rw [exactFee,exactFee,show 11-b=11-(b+1)+1 by omega, expectedSucc _ _ _ _ (by omega),
    show 11-(11-(b+1)+1)=b by omega]

theorem limit (k : Fin 3) (n : ℕ) (seen : Bool) (Q : Quotes (Fin n))
    (p : Rows (Event.width k) Q) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * normalized (Event.width k) seen Q := by
  refine (combine k n seen (exactProof _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply replay _ _ p 11 (by decide)
  constructor
  · intro j;unfold rootGroup;split <;> trivial
  intro j l _ _ h
  unfold rootGroup at h
  split at h <;> exact (h rfl).elim

#print axioms limit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
