import Uniform2754HighSourceOrderedEventOrdDrawWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (b : Fin 11) (K : Ticket → Prop)

def freeWord : Prop := ∀ y u, K (writeWord b y u) ↔ K y

theorem word_nonempty : Nonempty (WordIndex b) :=
  ⟨⟨0,by unfold Paths.radix; split_ifs <;> decide⟩⟩

theorem weight_word (hk : freeWord b K) (F : WordIndex b → ℚ) :
    weight K (fun y => F (readWord b y)) = probability K * avg F := by
  let _ := word_nonempty b
  let G := fun v : Ticket × WordIndex b => if K v.1 then F (readWord b v.1) else 0
  have h : avg G = avg (fun v => G (swapWord b v)) := by
    unfold avg
    exact congrArg (· / (Fintype.card (Ticket × WordIndex b) : ℚ))
      (Equiv.sum_comp (swap_twice b).toPerm G).symm
  rw [avgProd G,avgProd (fun v => G (swapWord b v))] at h
  have he : ∀ y : Ticket, avg (fun u : WordIndex b =>
      if K y then F u else 0) = if K y then avg F else 0 := by
    intro y
    by_cases hy : K y <;> simp [hy,avgConst]
  rw [←weight_const]
  unfold freeWord at hk
  simpa only [G,swapWord,hk,read_write,avgConst,he,weight] using h

theorem word_mass (hk : freeWord b K) (u : WordIndex b) :
    probability (fun y => K y ∧ readWord b y = u) = probability K / Fintype.card (WordIndex b) := by
  have h := weight_word b K hk (fun v => if v = u then 1 else 0)
  have he : avg (fun v => if v = u then (1 : ℚ) else 0) =
      1 / Fintype.card (WordIndex b) := by simp [avg]
  rw [he,←mul_div_assoc,mul_one] at h
  rw [←h]
  unfold probability weight
  apply congrArg avg
  funext y
  by_cases hy : K y <;> simp [Masks.ind,hy]

#print axioms word_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
