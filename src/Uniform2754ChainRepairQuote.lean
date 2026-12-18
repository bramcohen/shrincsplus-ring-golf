import Uniform2754ChainRepairSupport
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [DecidableEq H] {s q z r g : ℕ} {d : Fin 4} {A : Finset H}
    {xs : Row H} {ys : List (Row H)} {ds : List (Fin 4)}

def quote (s q z : ℕ) : ℕ → Offer H → ℚ
  | _,[] => 1
  | a,[]::ys => quote s q z a ys
  | a,((i,t)::xs)::ys =>
     weight (cut s t.d) (quota s q z t.d a) ((i,t)::xs) *
       quote s q z (a+((i,t)::xs).length) ys

theorem request.slot {i : H} {t : Ticket}
    (h : request s d g A ((i,t)::xs)) : t.d=d := by
  rcases h with u|⟨_,j,v,e,_,m,_⟩
  · rw [allowed] at u
    exact u.2.2.1.1
  cases e
  exact m.1

theorem schedule.quoteEq (h : schedule s q z ds A ys) :
    factor s q z ds A ys = quote s q z A.card ys := by
  induction ds generalizing A ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp [schedule] at h
  | cons d ds ih =>
    cases ys with
    | nil => simp [schedule] at h
    | cons xs ys =>
      rw [schedule] at h
      rw [factor,ih h.2,h.1.card.1]
      cases xs with
      | nil => simp [quote,weight]
      | cons j xs =>
        obtain ⟨i,t⟩ := j
        rw [quote,h.1.slot]

variable [Fintype H] {k : Fin 3} {x : _root_.Alias29.Digest.Ticket} {b : Sample H}
theorem fits.quoteEq (h : fits q z k b x s ys) :
    charge q z k b x s ys=quote s q z (direct k b x s).card ys := h.1.quoteEq
#print axioms fits.quoteEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
