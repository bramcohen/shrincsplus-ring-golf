import Alias29ContactsPairCapEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def orderedBill (B : Bill) := ∀ i w, B i false w ≤ B i true w

def lineItem (m : Mask) (P T : ℕ) (a : Fin 3) :=
  if m.Nonempty then (if a=2 then P+T else 0)
  else if a=0 then 8*T else if a=1 then 4*(P-T) else 0

theorem invoiceSum (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :
    invoice m P T F = ∑ a : Fin 3, lineItem m P T a * F a.val := by
  by_cases h : m.Nonempty <;> simp [invoice,lineItem,h,Fin.sum_univ_succ]

def markNext (i j out : Bool) (a : Fin 3) :=
  i || j || out || decide (a=2)

theorem markNeeded (i j : Bool) (d : Mask) (a : Fin 3) (P T : ℕ)
    (h : lineItem (needMask i d) P T a ≠ 0) :
    paid j d=true → markNext i j (pending d) a=true := by
  intro u
  by_cases z : j=true
  · simp [markNext,z]
  have v : d.Nonempty := by simpa [paid,Bool.eq_false_iff.mpr z] using u
  obtain ⟨s,e⟩ := v
  by_cases t : s=3
  · subst s;simp [markNext,pending,e]
  have w : (needMask i d).Nonempty := by
    refine ⟨⟨s.val+1,by omega⟩,?_⟩
    simp [needMask,e]
  have y : a=2 := by by_contra l;simp [lineItem,w,l] at h
  simp [markNext,y]

def channel (u b k : ℕ) (n : Bool → ℕ) (coarse i out : Bool) (s : ℕ) (a : Fin 3) :=
  ∑ d : Mask, if pending d=out then
    lineItem (needMask i d) (coefficient u b k n (needMask i d) d coarse false s)
      (coefficient u b k n (needMask i d) d coarse true s) a else 0

def rowsOf (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool) :=
  ∑ s ∈ range (populationSize w.k n+1), ∑ a : Fin 3, ∑ out : Bool,
    channel u b w.k n coarse i out s a * B out (markNext i j out a)
      (advanceWindow w q (populationSize w.k n) s a.val)

theorem channelUpper (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (B : Bill) (coarse : Bool)
    (v : orderedBill B) :
    subtotal u b q w i j n B coarse ≤ rowsOf u b q w i j n B coarse := by
  simp only [subtotal,invoiceSum,rowsOf,channel,sum_mul]
  rw [sum_comm (s:=(univ : Finset Mask))]
  apply sum_le_sum
  intro s _
  rw [sum_comm (s:=(univ : Finset Mask))]
  apply sum_le_sum
  intro a _
  rw [sum_comm (s:=(univ : Finset Bool))]
  apply sum_le_sum
  intro d _
  rw [sum_eq_single (pending d)]
  · rw [if_pos rfl]
    by_cases h : lineItem (needMask i d) (coefficient u b w.k n (needMask i d) d coarse false s)
        (coefficient u b w.k n (needMask i d) d coarse true s) a=0
    · rw [h,zero_mul,zero_mul]
    apply Nat.mul_le_mul_left
    have f := markNeeded i j d a _ _ h
    cases e : paid j d
    · cases markNext i j (pending d) a
      · exact le_rfl
      exact v _ _
    rw [f e]
  · intro out _ ne;rw [if_neg (Ne.symm ne),zero_mul]
  simp
#print axioms channelUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
