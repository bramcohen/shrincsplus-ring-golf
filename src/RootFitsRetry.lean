import RootFitsDraw
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
noncomputable section
set_option maxHeartbeats 400000
set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.auxLemma false
set_option maxRecDepth 2600
set_option exponentiation.threshold 5000
attribute [local irreducible] Offer.attempt Offer.decode Offer.failure Offer.position Scan.gate acceptSplit

structure Ordinary (F : Frozen) (a : Bad) : Prop where
  ok : ∀ p, failure F (pos p) = none ↔ p ∈ live a
  two : ∀ p, failure F (pos p) = some 2 → p.2.2 ∈ a.tail
  three : ∀ p, failure F (pos p) ≠ some 3

def clean (a : Bad) (s : State) : Prop :=
  ∀ p ∈ live a, s.bad3.contains (pos p).lf3 = false ∧
    s.bad2.contains ((pos p).lf3,(pos p).lf2) = false

variable {F : Frozen} {a : Bad} {s : State}

theorem survives (a : Bad) (t : P) (h : t ∈ live a) : t.2.2 ∉ a.tail := by
  simp only [live,mem_sdiff,mem_union,secondCut,mem_product,mem_univ,true_and] at h
  exact fun z => h (Or.inr z)
attribute [local irreducible] live
theorem markSafe (o : Ordinary F a) (h : clean a s) (p : P) (k : ℕ)
    (e : failure F (pos p) = some k) : clean a (mark s (pos p) k) := by
  intro t ht
  obtain ⟨i,j⟩ := h t ht
  have nk : k ≠ 3 := fun u => o.three p (u ▸ e)
  simp only [mark,nk,if_false,i,true_and]
  split
  · next eq =>
    subst k
    have neq : ((pos p).lf3,(pos p).lf2) ≠ ((pos t).lf3,(pos t).lf2) := by
      intro he
      have z : p.2.2 = t.2.2 := Prod.ext (Fin.ext (Prod.mk.inj he).2) (Fin.ext (Prod.mk.inj he).1)
      have q : t.2.2 ∈ a.tail := z ▸ o.two p e
      exact survives a t ht q
    simpa [List.contains_cons,neq,Ne.symm neq] using j
  · exact j

theorem checkAt (o : Ordinary F a) (h : clean a s) (p : P) (x : Draw) :
    clean a (if skip s (pos p) then s else
      Offer.failedAt.match_1 (fun _ => State)
        (status (attempt F (pos p) (Grid.Join.CoverageSplit.RootInput.unpack (Offer.owners (pos p)) x)))
        (fun k => mark s (pos p) k) (fun _ => s)) := by
  rw [eval_attempt]
  split
  · exact h
  · cases e : failure F (pos p) with
    | none => exact h
    | some k => exact markSafe o h p k e

theorem checkLocation (o : Ordinary F a) (h : clean a s) (l : Location) (x : Draw) :
    clean a (if skip s (Offer.position l) then s else
      Offer.failedAt.match_1 (fun _ => State)
        (status (attempt F (Offer.position l) (Grid.Join.CoverageSplit.RootInput.unpack (Offer.owners (Offer.position l)) x)))
        (fun k => mark s (Offer.position l) k) (fun _ => s)) := by
  rw [observed]
  exact checkAt o h (locate l) x

theorem safeAt (o : Ordinary F a) (h : clean a s) (x : Option Accepted) :
    clean a (failedAt F s x) := by
  cases x with
  | none => exact h
  | some z => exact checkLocation o h (acceptSplit z).1 (acceptSplit z).2

theorem safe (o : Ordinary F a) (h : clean a s) (d : Digest) :
    clean a (failed F s d) :=
  safeAt o h (Offer.decode F d)

theorem kept (o : Ordinary F a) (h : clean a s) (l : Location) :
    (plan F).keep s l = true ↔ s.rej ≤ 25 ∧ locate l ∈ live a := by
  change (!(skip s (position l)) && (failure F (position l)).isNone) = true ↔ _
  rw [observed]
  by_cases t : locate l ∈ live a
  · have b := (o.ok _).mpr t
    simp only [skip,(h _ t).1,(h _ t).2]
    simp [b,t]
  · have b := mt (o.ok _).mp t
    simp [b,t]

def charge {A : Type} (f : A → ℚ) (x : Option A) :=
  match x with | some u => f u | none => 0

def now (F : Frozen) (s : State) (f : P → Choice → ℚ) (d : Digest) :=
  charge (fun u => received f (acceptSplit u).1 (acceptSplit u).2) (pick F s d)

theorem generic {A D L X : Type} [Fintype A] [Fintype D] [Nonempty A] (u : A ↪ D) (e : A ≃ L × X) (b : L → Bool)
    (f : L → X → ℚ) (q : Prop) [Decidable q] (v : L → Prop) [DecidablePred v]
    (hb : ∀ l, b l = true ↔ q ∧ v l) (d : D) :
    charge (fun x => f (e x).1 (e x).2) (Scan.decideAt u e b d) =
      if q then readAt u d (fun a => if v (e a).1 then f (e a).1 (e a).2 else 0) 0 else 0 := by
  classical
  unfold charge Scan.decideAt readAt
  by_cases ex : ∃ x, u x = d
  · rw [dif_pos ex,dif_pos ex]
    by_cases h : q
    · by_cases j : v (e ex.choose).1 <;> simp [hb,h,j]
    · simp [hb,h]
  · simp [ex]

theorem nowEq (o : Ordinary F a) (h : clean a s) (f : P → Choice → ℚ) (d : Digest) :
    now F s f d = if s.rej ≤ 25 then readAt (Scan.gate ((plan F).carry s)) d
      (acceptedVal a f) 0 else 0 := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let _ : Nonempty Accepted := ⟨acceptSplit.symm (⟨0,by decide⟩,Classical.arbitrary Draw)⟩
  unfold now
  rw [reduce]
  exact generic (Scan.gate ((plan F).carry s)) acceptSplit ((plan F).keep s) (received f) (s.rej ≤ 25)
    (fun l => locate l ∈ live a) (kept o h) d

def unitPay : P → Choice → ℚ := fun _ _ => 1

theorem unitTarget (a : Bad) : target a unitPay = 1 := by
  change (draw a).ev (fun _ => umean Choice (fun _ => 1)) = 1
  simp only [umean_const,RootGame.const]

theorem step (o : Ordinary F a) (h : clean a s) (f : P → Choice → ℚ) :
    umean Digest (now F s f) = umean Digest (now F s unitPay) * target a f := by
  have aux (g : P → Choice → ℚ) : now F s g = fun d =>
      if s.rej ≤ 25 then readAt (Scan.gate ((plan F).carry s)) d (acceptedVal a g) 0 else 0 :=
    funext (nowEq o h g)
  rw [aux f,aux unitPay]
  by_cases t : s.rej ≤ 25
  · simp only [t,if_true,gated,unitTarget,mul_one,mul_assoc]
  · simp only [t,if_false,umean_const,zero_mul]
#print axioms safe
#print axioms step
end
end Short2755.Primary.RootGame.FitsCert
