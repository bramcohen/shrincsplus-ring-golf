import Uniform2754OutsideTripleExceptionPin
import Uniform2754OutsideTripleMandatoryCenter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r x : Ticket}
    {i : Fin n} {W : Bucket n → ℚ} {Q : ℚ} {e : Token}

theorem centerAfter (sameSite : (Event.path k x).site (t+1) = (Event.path k r).site (t+1))
    (tok : e ∈ tokens) : ¬ At k t r e x := by
  intro h
  let p := Event.tapes k (fun _ : Fin 1 => x)
  have a : (firstFrame k r t).atSite 0 (p.pos 0 (t+1+0)) 1 := by
    change (firstFrame k r t).atSite 0 ((Event.path k x).site (t+1)) 1
    rw [sameSite,(Event.path k r).follows t]
    unfold firstFrame Sibling
    cases u : (Event.path k r).dir t <;>
      simp [FrameOf.atSite,orient,size,Geometry.same,_root_.Short2755.Primary.RootGame.Alias29.step]
  have path := FrameOf.advanceSite (f:=firstFrame k r t) (p:=p) (t:=t+1) (a:=0) a e.1
  rw [Nat.zero_add] at path
  obtain ⟨w,l,u,d⟩ := path
  have eq : Geometry.same (size e.1*1+w) (1024+e.2) := Eq.trans d h.2.2
  obtain ⟨lo,hi⟩ := (mem_tokens e).mp tok
  have cap := size_mono (show e.1 ≤ 9 by omega)
  change size e.1 ≤ 512 at cap
  have b : (e.2:ℤ) ≤ size e.1 := by unfold size; exact_mod_cast hi
  unfold Geometry.same at eq
  omega

/-- A centered label is ineligible until the marker is at least
eleven turns past that centering. This includes the center just after t. -/
def centeredFor (k : Fin 3) (t : ℕ) (r : Ticket) (e : Token) (x : Ticket) :=
  ∃ s, s ≤ t+1 ∧ t+1+e.1 < s+11 ∧
    (Event.path k x).site s = (Event.path k r).site s

theorem centerSilent (sameSite : centeredFor k t r e x)
    (tok : e ∈ tokens) : ¬ At k t r e x := by
  obtain ⟨s,le,young,eq⟩ := sameSite
  by_cases h : s = t+1
  · subst s; exact centerAfter eq tok
  intro hit
  let p := Event.tapes k (fun _ : Fin 1 => x)
  obtain ⟨_,hi⟩ := (mem_tokens _).mp tok
  have mark : (firstFrame k r t).marker p (t+1) e.1 e.2 0 :=
    ⟨by omega,by unfold size;exact_mod_cast hi,hit.2.2⟩
  have gap := Mandatory.center (p:=p) (i:=0) (j:=t) (s:=s) (Event.path k r)
    (by omega) eq mark
  omega

theorem centerRate (tok : e ∈ tokens) {j : Fin n}
    (centered : ∀ a, W a ≠ 0 → centeredFor k t r e (a j)) :
    Local k t r W j e 0 := by
  intro a
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i h
    have z : W (update a j x) = 0 := by
      by_contra ne
      have g := centered _ ne
      rw [update_self] at g
      exact centerSilent g tok h
    exact z.le
  exact le_rfl

/-- The free set may vary with the token. A centered label is exempt
even if its complete later direction stream is prescribed. -/
theorem centerExclude (eligible : Token → Finset (Fin n))
    (centered : ∀ e ∈ tokens, ∀ j, j ≠ i → j ∉ eligible e →
      ∀ a, W a ≠ 0 → centeredFor k t r e (a j))
    (rates : ∀ e ∈ tokens, ∃ p : Fin n → ℚ, (∀ j,0 ≤ p j) ∧
      (∑ j ∈ eligible e,p j) ≤ Q/2048 ∧
      ∀ j ∈ eligible e, j ≠ i → Local k t r W j e (p j)) :
    ExceptRates k t r W i Q := by
  intro e he
  obtain ⟨p,nn,budget,loc⟩ := rates e he
  refine ⟨fun j => if j ∈ eligible e then p j else 0,
    fun j => ite_nonneg (nn j) le_rfl,?_,?_⟩
  · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    exact budget
  intro j ne
  dsimp only
  split
  · rename_i h
    exact loc j h ne
  rename_i h
  exact centerRate he (centered e he j ne h)

#print axioms centerExclude
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
