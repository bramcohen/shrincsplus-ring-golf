import Uniform2754HighSourceDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
abbrev Data := Fin 64 × Bits 46 × Vector11 × Fin 255
def deal : Ticket ≃ Data :=
  Wide.draw.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) splitRanks))

def append (t : Fin 46) (cut : ℕ) (a b : Data) : Data :=
  (a.1,(fun j => if t<j then b.2.1 j else a.2.1 j),
    (fun j => if cut ≤ j.val then b.2.2.1 j else a.2.2.1 j),b.2.2.2)

def exchange (t : Fin 46) (cut : ℕ) (out : Bool) (z : Data × Data) :=
  if z.1.2.1 t=out then
    (append t cut z.1 z.2,append t cut z.2 z.1)
  else z

theorem back (t : Fin 46) (cut : ℕ) (a b : Data) :
    append t cut (append t cut a b) (append t cut b a)=a := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext j
    simp only [append]
    split <;> rfl
  funext j
  simp only [append]
  split <;> rfl

theorem exchangeTwice (t : Fin 46) (cut : ℕ) (out : Bool) :
    Function.Involutive (exchange t cut out) := by
  rintro ⟨a,b⟩
  by_cases h : a.2.1 t=out
  · have e : (append t cut a b).2.1 t=out := by simp [append,h]
    simp only [exchange,h,if_true,e,back]
  simp [exchange,h]

def complement (t : Fin 46) (a : Data) : Data :=
  (a.1,(fun j => if j=t then !a.2.1 j else a.2.1 j),a.2.2)
theorem flipTwice (t : Fin 46) : Function.Involutive (complement t) := by
  intro a
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  by_cases e : j=t <;> simp [complement,e]

def rearrange (t : Fin 46) (cut : ℕ) (out : Bool) : Equiv.Perm (Data × Data) :=
  (exchangeTwice t cut out).toPerm.trans
    (Equiv.prodCongr (flipTwice t).toPerm (Equiv.refl _))

def couple (t : Fin 46) (cut : ℕ) (out : Bool) : Equiv.Perm (Ticket × Ticket) :=
  (Equiv.prodCongr deal deal).trans ((rearrange t cut out).trans (Equiv.prodCongr deal deal).symm)

theorem coupledData (t : Fin 46) (cut : ℕ) (out : Bool) (a b : Ticket) :
    (deal (couple t cut out (a,b)).1,deal (couple t cut out (a,b)).2) =
      rearrange t cut out (deal a,deal b) := by
  exact (Equiv.prodCongr deal deal).apply_symm_apply _
#print axioms coupledData
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
