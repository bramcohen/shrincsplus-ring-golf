import Uniform2754ChainBinsProfile
import Uniform2754ChainHistorySplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paired.ChainHistory Paths Paired.DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {p : X → Path} {key : X → Fin u} {v : Word44} {g : H → Paired.Status}

def valid (b : ℕ) (s : H → Kind) :=
  (∀ j, b = 0 → s j = .center ∨ s j = .free) ∧
  (∀ j, s j = .fresh → 2 ≤ b) ∧
  (∀ j, s j = .older → 3 ≤ b)

omit [Fintype H] [DecidableEq H] in
theorem validHistory {S : H → Finset X} {M : H → ℚ} {w : Path}
    (old : ∀ j, Paired.History p key w (S j) b (M j) (g j)) :
    valid b (fun j => kind b (g j)) := by
  have aux (j : H) :
      (b=0 → kind b (g j) = .center ∨ kind b (g j) = .free) ∧
      (kind b (g j) = .fresh → 2 ≤ b) ∧ (kind b (g j) = .older → 3 ≤ b) := by
    have h := old j
    cases e : g j with
    | centered | pending => simp [kind]
    | released a i r t =>
      rw [e] at h
      have n := h.2.2.1
      simp only [kind,ageKind,blocks]
      split_ifs <;> simp <;> omega
  exact ⟨fun j => (aux j).1,fun j => (aux j).2.1,fun j => (aux j).2.2⟩

def Check (u b : ℕ) (F G : Table H) :=
  ∀ s, valid b s → ∀ t i, i ≤ 65 → profile u b s t G i ≤ F s i

theorem validStep (hu : Width u) (p : X → Path) (key : X → Fin u) (v : Word44)
    {F G : Table H} (nz : ∀ s j, 0 ≤ G s j)
    (ok : Check u b F G) : Step p key v b F G := by
  intro g S M old _ _ i hi
  obtain ⟨t,e⟩ := profilePrice hu old nz
  exact (e i).trans (ok _ (validHistory old) t i hi)

variable [DecidableEq X]

theorem splitLast (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {c : ℚ} {F : Table H}
    (last : ∀ g i, i ≤ 65 → endCost (tightPrice (proxy ∘ g)) (Fintype.card H) (count g) c i / c ≤
       F (fun j => kind 11 (g j)) i) : Final p key v c F := by
  intro g S M old og
  exact ⟨tightPrice (proxy ∘ g),ticketPositive _,splitTerminal hu hw old og,last g⟩

variable [Fintype X]
def initial (u q : ℕ) (f : ℕ → ℚ) :=
  (∑ k ∈ range (q+1), (q.choose k : ℚ)*(((u-1:ℕ):ℚ)^(q-k)*f k)) / (u:ℚ)^q

theorem evaluate (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44)
    {c : ℚ} (hc : 0 < c)
    {F : ℕ → Table H} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (ok : ∀ b < 11, Check u b (F b) (F (b+1)))
    (last : Final p key v c (F 11))
    (i : ℕ) (hi : i ≤ 65) (f : ℕ → ℚ)
    (e : ∀ K : Finset H, F 0 (fun j => kind 0 (Paired.rootGroup K j)) i = f K.card) :
    avg (fun a : H → X => value p v (unitTerms p v c hc.le) a 0 i) ≤
      initial u (Fintype.card H) f := by
  have q : Good (H:=H) p key v (unitTerms p v c hc.le) 0 (F 0) :=
    allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) nz
      (fun b hb => validStep hu p key v (nz _ hb) (ok b hb))
      (lastGood p key v hu hw hc last) 0 (by decide)
  have z := root p key v hu auth q i hi
  rw [binomial u _ _ f e] at z
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]
  rfl
#print axioms evaluate
#print axioms splitLast
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
