import Uniform2754ChainLateProofFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {B : Type} [Fintype B] [DecidableEq B]

def windowCount (h : B → ℕ) (R : B → ℕ) (l u : ℕ) :=
  signalTally h fun v => decide (l < R v ∧ R v ≤ u)

theorem windowEq {r : Fin n → ℕ} (g : Fin n → B) (R : B → ℕ)
    (hr : ∀ i, R (g i) = r i) (l u : ℕ) :
    windowCount (freq g) R l u = (period r l u).card := by
  simp only [windowCount,signalTallyEq,period,decide_eq_true_eq,hr]

def blockFlags (h : B → ℕ) (f : B → ℚ) (R : B → ℕ) (l u : ℕ) :=
  ((paidBlocks h f R).filter (fun b => l ≤ 4*b ∧ 4*b < u)).card

theorem flagEq {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s)
    (l u : ℕ) (hl : l%4=0) (hu : u%4=0) :
    (s ∩ period r l u).card = blockFlags (freq g) f R l u := by
  have pos (i) (hi : i ∈ s) : 0 < r i := by
    have z := hs.1 i hi
    by_contra! h
    have eq : r i = 0 := by omega
    simp [eq,rawFactor] at z
  unfold blockFlags
  refine card_bij (fun i _ => (r i-1)/4) ?_ ?_ ?_
  · intro i hi
    obtain ⟨m,a⟩ := mem_inter.mp hi
    have e := (mem_filter.mp a).2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g i,?_,by rw [hr]⟩,by omega⟩
    exact (chargedIff g f _).mpr ⟨⟨i,rfl⟩,by rw [hf]; exact hs.1 i m⟩
  · exact fun _ hi _ hz e => hs.2.1 (mem_inter.mp hi).1 (mem_inter.mp hz).1 e
  · intro b hb
    obtain ⟨m,rangeB⟩ := mem_filter.mp hb
    obtain ⟨v,c,e⟩ := mem_image.mp m
    obtain ⟨⟨i,rfl⟩,p⟩ := (chargedIff g f v).mp c
    rw [hf] at p
    rw [hr] at e
    obtain ⟨a,ha,eq,_⟩ := hs.2.2 i p
    have pa := pos a ha
    exact ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩,eq.trans e⟩

def profileByType (n j : ℕ) (h : B → ℕ) (f : B → ℚ) (R : B → ℕ) :=
  let b := j-j%4
  let w := windowCount h R b (j+1)
  packed n (w+windowCount h R (b-4) b+windowCount h R (b-8) (b-4)+
    if j%4<2 then windowCount h R (b-12) (b-8) else 0)
    ((if w>0 then 1 else 0)+blockFlags h f R (b-4) b+blockFlags h f R (b-8) (b-4))
    (if j%4=0 then blockFlags h f R (b-12) (b-8) else 0)

theorem readProfile {y : Bucket n} {r : Fin n → ℕ} {s : Finset (Fin n)}
    (g : Fin n → B) (f : B → ℚ) (R : B → ℕ)
    (hf : ∀ i, f (g i) = rawFactor k x (y i) j (r i))
    (hr : ∀ i, R (g i) = r i)
    (hs : peakSet k x y j r s) :
    runProfile j r s = profileByType n j (freq g) f R := by
  let b := j-j%4
  have w := flagEq g f R hf hr hs
  simp only [runProfile,profileByType,windowEq g R hr]
  rw [w (b-4) b (by unfold b;omega) (by unfold b;omega),
    w (b-8) (b-4) (by unfold b;omega) (by unfold b;omega),
    w (b-12) (b-8) (by unfold b;omega) (by unfold b;omega)]

#print axioms readProfile
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
