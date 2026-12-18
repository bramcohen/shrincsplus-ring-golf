import Uniform2754HighSourceJointPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

abbrev Masses := ℚ × ℚ × ℚ
def total (x y z : Masses) :=
  x.1 * (y.2.1 * z.2.2 + y.2.2 * z.2.1) +
  x.2.1 * (y.1 * z.2.2 + y.2.2 * z.1) +
  x.2.2 * (y.1 * z.2.1 + y.2.1 * z.1)

def bill (m : Masses) (x : Weights) : Masses :=
  (m.1*(x.1/2048),m.2.1*(x.2.1/2048),m.2.2*(x.2.2/2048))

theorem total_le {x y z a b c : Masses} (h : 0 ≤ x) (i : 0 ≤ y) (j : 0 ≤ z)
    (u : x ≤ a) (v : y ≤ b) (w : z ≤ c) : total x y z ≤ total a b c := by
  simp only [Prod.le_def,Prod.fst_zero,Prod.snd_zero] at h i j u v w
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨i₁,i₂,i₃⟩ := i
  obtain ⟨j₁,j₂,j₃⟩ := j
  obtain ⟨u₁,u₂,u₃⟩ := u
  obtain ⟨v₁,v₂,v₃⟩ := v
  obtain ⟨w₁,w₂,w₃⟩ := w
  unfold total
  gcongr <;> first | positivity | nlinarith

theorem exactBill (m : Masses) (x y z : Weights) :
    total (bill m x) (bill m y) (bill m z) =
    (m.1*m.2.1*m.2.2) * perm x y z / 2048^3 := by
  simp only [bill,perm,total,Nat.cast_add,Nat.cast_mul]
  ring

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)

def Prefix.fees : Masses := (probability P.A,probability P.B,probability P.C)
abbrev Stop := Option (ℕ × Site)
def rates : Stop → Weights
  | none => (1,1,1)
  | some (d,r) => P.weights d r

def costs : Stop → Masses
  | none => bill P.fees (1,1,1)
  | some (d,r) => (probability (pin k t d r P.A),probability (pin k t d r P.B),
      probability (pin k t d r P.C))

def suitable (lag i j l u : ℕ) : Stop → Prop
  | none => i+j+l≤u
  | some (d,r) => u < i+j+l ∧ (if u < i then lag+4 else if u < i+j then lag+8 else lag+12) ≤ d ∧
      Role P d r

theorem singleBound {lag i j l u : ℕ} {a : Stop} (e : suitable P lag i j l u a) :
    0 ≤ costs P a ∧ costs P a ≤ bill P.fees (rates P a) ∧ adm s lag i j l u (rates P a) := by
  cases a with
  | none =>
    simp only [suitable] at e
    refine ⟨?_,le_rfl,?_⟩
    · simp only [costs,bill,Prefix.fees,Prod.le_def,Prod.fst_zero,Prod.snd_zero]
      exact ⟨mul_nonneg (probNN _) (by norm_num),mul_nonneg (probNN _) (by norm_num),
        mul_nonneg (probNN _) (by norm_num)⟩
    rw [adm,if_neg (not_lt.mpr e)]
    rfl
  | some m =>
    obtain ⟨d,r⟩ := m
    obtain ⟨a,b,q⟩ := e
    obtain ⟨w,h⟩ := single P q
    simp only [costs,rates,bill,Prefix.fees,Prod.le_def,Prod.fst_zero,Prod.snd_zero]
    refine ⟨⟨probNN _,probNN _,probNN _⟩,w,?_⟩
    rw [adm,if_pos a]
    exact ⟨_,_,b,h⟩
#print axioms singleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
