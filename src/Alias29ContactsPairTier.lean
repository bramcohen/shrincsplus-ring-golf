import Alias29ContactsPairReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500
variable (k : Fin 3) (n : ℕ)
def more (a : Bucket n) (y : Ticket) : Bucket (n+1) := Fin.cons y a
@[simp] theorem moreAt (a : Bucket n) (y : Ticket) (j : Fin n) :
    more n a y j.succ = a j := by simp [more]
def insertOne : Bucket (n+1) ≃ Bucket n × Ticket where
  toFun a := (fun j => a j.succ,a 0)
  invFun y := more n y.1 y.2
  left_inv a := by funext i;cases i using Fin.cases <;> simp [more]
  right_inv y := by ext <;> simp [more]

variable (a : Bucket n) (y x : Ticket)
theorem growing (h : branch true k n a x) :
    branch true k (n+1) (more n a y) x := by
  let b := more n a y
  let D (t : ℕ) := Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t
  have extend (j : ℕ) : Direct (Event.tapes k a) (Event.path k x) (Event.digits ∘ a)
      (Event.digits x) j → D j := by
    rintro (⟨i,t⟩|⟨i,t,u⟩)
    · exact Or.inl ⟨i.succ,by simp only [Event.tapes,b,moreAt];exact t⟩
    exact Or.inr ⟨i.succ,by simp only [Event.tapes,b,moreAt];exact t,
      by simp only [Function.comp_apply,b,moreAt];exact u⟩
  have guard : Guard (Event.terminal k ∘ b) (Event.terminal k x) := by
    have p : Guard (Event.terminal k ∘ a) (Event.terminal k x) := h.elim
      (fun t => t.1.2) (fun t => t.2.2)
    rw [Masks.splitGuard] at p ⊢
    intro i;obtain ⟨j,t⟩ := p i
    exact ⟨j.succ,by simp only [Function.comp_apply,b,moreAt];exact t⟩
  by_cases e : ∀ j<44, D j
  · exact Or.inr ⟨rfl,e,guard⟩
  have q := h.resolve_right (fun t => e fun j l => extend j (t.2.1 j l))
  push Not at e
  refine Or.inl ⟨⟨?_,guard⟩,e,?_⟩
  · intro j hj
    rcases q.1.1 j hj with t|⟨p,r,u⟩
    · exact Or.inl (Event.joined_mono k a b (fun i => ⟨i.succ,moreAt ..⟩) _ _ _ t)
    exact Or.inr ⟨p.succ,by simp only [Event.tapes,moreAt];exact r,
      by simp only [Function.comp_apply,moreAt];exact u⟩
  intro j hj
  rcases q.2.2 j hj with d|t
  · exact Or.inl (extend _ d)
  right;intro z;obtain ⟨p,r⟩ := t z
  exact ⟨p.succ,by simp only [Event.tapes,moreAt];exact r⟩

theorem tierOne : occurrenceCost (branch true) k n ≤ occurrenceCost (branch true) k (n+1) := by
  unfold occurrenceCost
  rw [avgCongr (insertOne n),avgProd]
  apply avgMono
  intro a
  rw [←avgConst (A:=Ticket) (Load.unitCap k * _)]
  apply avgMono
  intro y
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  simp only [Masks.ind]
  split
  · rename_i h
    exact (if_pos (growing k n a y x h)).symm.le
  split <;> norm_num

theorem tier {m : ℕ} (h : n ≤ m) :
    occurrenceCost shallow k n + occurrenceCost directHit k n ≤
    occurrenceCost shallow k m + occurrenceCost directHit k m := by
  have p := monotone_nat_of_le_succ (f:=occurrenceCost (branch true) k) (tierOne k) h
  simpa only [branchPrice,if_true] using p
#print axioms tier
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
