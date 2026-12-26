import Uniform2754ChainRimWarmBridge
import Uniform2754OrdinaryHistoryDrawScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}


def pairRate (v : Status) (u : ℕ) : Option Wide.Ticket → Option Wide.Ticket → Bool → ℚ
  | none,none => Warm.basicWeight v 1
  | none,some c => fee (32+c.d.val) c.j (options 8 c.j c.n) (c.rate u 8 v)
  | some t,o => chain (28+t.d.val) t.j (options 8 t.j t.n) (t.rate u 7 v) o

section
variable {D R K : Finset X} {v : Status} {a z₈ : ℚ} {l : Run}
omit [DecidableEq X] in
theorem onlyLate (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w D 8 a v) (s : R ⊆ D) (ne : R.Nonempty) (sub : K ⊆ R)
    (model : ∀ x ∈ R,Models (p x) w 32 l)
    (next : Paired.History p key w R 9 z₈ (v.after 8 (.plain l) true))
    (o : Option Wide.Ticket) (dark : ∀ t,o=some t → l=.dark)
    (hit : ∀ t,o=some t → ∀ x ∈ K,t.keeps 32 (p x) w) :
    Input p w K (pairStatus (v.after 8 (.plain l) true) none o)
      (fun e => z₈ * pairRate (v.after 8 (.plain l) true) u none o e) := by
  cases o with
  | none =>
    simp only [pairRate,pairStatus,nameAfter,←Warm.normalScale]
    exact Warm.basic hu hw (smaller next sub)
  | some t =>
    obtain rfl := dark t rfl
    change Paired.History p key w R 9 z₈ v at next
    have before := darkOld old s ne model next
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw before)
    have h := t.load hw before (by decide) le_rfl n sub (hit t rfl)
    change Input p w K .pending (fun y =>
      z₈ * fee (32+t.d.val) t.j (options 8 t.j t.n) (t.rate u 8 v) y)
    simp only [←scaleFee]
    exact feeInput (fromClub h) (by omega) (reaches (hit t rfl))
end

def preciseRates (U : Finset H) (v : H → Status) (u : ℕ)
    (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) :=
  if j ∈ U then B j (o.2 j) else pairRate (v j) u (o.1 j) (o.2 j)

omit [Fintype H] [DecidableEq X] in
theorem preciseOwner (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,∀ o : Option Wide.Ticket,(∀ t,o=some t → b j=.dark) →
      ∀ D ⊆ L j,(∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w) →
      Input p w D .pending (fun y => N j * B j o y))
    (i e : Plan H) (di : ∀ j t,i j=some t → Witness.block U r j=.plain .dark ∧ b j=.dark)
    (de : ∀ j t,e j=some t → b j=.dark) (j : H) :
    let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    Input p w (pairBox p L w (i,e) j) (names U v (i,e) j)
      (fun y => N j * preciseRates U v u B (i,e) j y) := by
  intro v
  have sb : pairBox p L w (i,e) j ⊆ L j := filter_subset _ _
  have st := sb.trans (sl j)
  have last : ∀ t,e j=some t → ∀ a ∈ pairBox p L w (i,e) j,t.keeps 32 (p a) w :=
    fun t ht _ hx => (mem_filter.mp hx).2.2 t ht
  by_cases used : j ∈ U
  · simp only [names,preciseRates,if_pos used]
    exact selected j used (e j) (de j) _ sb last
  simp only [names,preciseRates,if_neg used]
  unfold v
  cases hf : i j with
  | none =>
    exact onlyLate hu hw (mid j) (sz j) (nz j) st (mz j) (next j) (e j) (de j) last
  | some t =>
    obtain ⟨a,l⟩ := di j t hf
    rw [Witness.block,if_neg used] at a
    have one := mid j
    have two := next j
    have mm := mv j
    unfold plainAfter afterwards at one two ⊢
    rw [a] at one two mm ⊢
    have model := mz j
    rw [l] at model two ⊢
    change Paired.History p key w (V j) 8 (A j) (g j) at one
    change Paired.History p key w (Z j) 9 (N j) (g j) at two
    have prev := darkOld (old j) ((sz j).trans (sv j)) (nz j)
      (fun x hx => (mm x (sz j hx)).1) (darkOld one (sz j) (nz j) model two)
    have n := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw prev)
    have hit : ∀ a ∈ pairBox p L w (i,e) j,t.keeps 28 (p a) w :=
      fun _ hx => (mem_filter.mp hx).2.1 t hf
    have h := t.load hw prev le_rfl (by decide) n st hit
    change Input p w _ .pending (fun y =>
      N j * chain (28+t.d.val) t.j (options 8 t.j t.n) (t.rate u 7 (g j)) (e j) y)
    rw [←scaleChain]
    exact chainInput (fromClub h) (by omega) (by omega) (reaches hit) _ last

theorem preciseRestricted (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (U : Finset H) (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ U,∀ o : Option Wide.Ticket,(∀ t,o=some t → b j=.dark) →
      ∀ D ⊆ L j,(∀ t,o=some t → ∀ a ∈ D,t.keeps 32 (p a) w) →
      Input p w D .pending (fun y => N j * B j o y))
    (rules : Draws.Rules) (fuel : ℕ) (sub : P ⊆ Fintype.piFinset L)
    (Y : ∀ x : Row H 8,Menu q z b x)
    (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    let v := plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
    (∑ a ∈ P,laterMass rules fuel q z d m r b (p ∘ a) w U * nextBill (p ∘ a) w Y) ≤
      (∏ j,N j)*charge rules fuel q z d m r b U Y (preciseRates U v u B) (names U v) T := by
  intro v
  apply terminalBound rules fuel sub _ _ _ _ _ T cap
  intro x i hi e he
  exact preciseOwner hu hw old sv nv sz nz sl mv mz mid next U B selected i.1 e.1
    ((remaining rules fuel q z d m r b U).dark i hi) ((Y x).dark e he)

#print axioms preciseRestricted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
