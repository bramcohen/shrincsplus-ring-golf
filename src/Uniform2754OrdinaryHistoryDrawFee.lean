import Uniform2754OrdinaryHistoryDrawOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

section
variable {X I : Type} {U : Finset X} {A : Finset I}

theorem countCover (L : I → Finset X) (W : I → ℚ)
    (cover : ∀ a ∈ U,∃ i ∈ A,a ∈ L i) (each : ∀ i ∈ A,((L i).card:ℚ) ≤ W i) :
    (U.card:ℚ) ≤ ∑ i ∈ A,W i := by
  let : DecidableEq X := Classical.typeDecidableEq X
  have sub : U ⊆ A.biUnion L := fun a ha => mem_biUnion.mpr (cover a ha)
  have h := (card_le_card sub).trans (card_biUnion_le (s:=A) (t:=L))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum each

theorem unionInput {p : X → Path} {w : Path} (L : I → Finset X) (W : I → Bool → ℚ)
    (cover : ∀ a ∈ U,∃ i ∈ A,a ∈ L i) (each : ∀ i ∈ A,Input p w (L i) .pending (W i)) :
    Input p w U .pending (fun y => ∑ i ∈ A,W i y) := by
  refine ⟨Or.inl rfl,fun y => sum_nonneg (fun i hi => (each i hi).low _),?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,mem⟩ := cover a ha
    exact (each i hi).start _ mem
  · intro r v z
    rw [mul_sum]
    refine countCover (fun i => Partial.pool p w (L i) r) _ ?_
      (fun i hi => (each i hi).runs r v z)
    intro a ha
    obtain ⟨mem,g⟩ := mem_filter.mp ha
    obtain ⟨i,hi,h⟩ := cover a mem
    exact ⟨i,hi,mem_filter.mpr ⟨h,g⟩⟩
  · intro y hy
    refine countCover (fun i => (L i).filter fun x => (p x).site 44=y) _ ?_
      (fun i hi => (each i hi).guard y hy)
    intro a ha
    obtain ⟨mem,g⟩ := mem_filter.mp ha
    obtain ⟨i,hi,h⟩ := cover a mem
    exact ⟨i,hi,mem_filter.mpr ⟨h,g⟩⟩
  intro e he
  rw [sum_mul]
  refine countCover (fun i => bandBox p w (L i) .dark (some e)) _ ?_
    (fun i hi => (each i hi).marks e he)
  intro a ha
  obtain ⟨mem,g⟩ := mem_filter.mp ha
  obtain ⟨m,v⟩ := mem_product.mp mem
  obtain ⟨i,hi,h⟩ := cover _ m
  exact ⟨i,hi,mem_filter.mpr ⟨mem_product.mpr ⟨h,v⟩,g⟩⟩
end

variable {X : Type} {p : X → Path} {w : Path} {U : Finset X}
  {i j : ℕ} {D : Finset ℤ} {M N : ℚ}

def reach (p : X → Path) (w : Path) (U : Finset X) (i j : ℕ) (D : Finset ℤ) :=
  ∀ a ∈ U,∃ x ∈ D,x < size j ∧ markAt (p a) w i j x

def fee (i j : ℕ) (D : Finset ℤ) (M : ℚ) (y : Bool) :=
  if y then if 0 ∈ D then reused i j M else Full2754.Positive.reused i j M
  else D.card*M

def chain (i j : ℕ) (D : Finset ℤ) (M : ℚ) : Option Wide.Ticket → Bool → ℚ
  | none => fee i j D M
  | some t => fee (32+t.d.val) t.j (options 8 t.j t.n) (fee i j D M true)

theorem scaleFee (i j : ℕ) (D : Finset ℤ) (M N : ℚ) (y : Bool) :
    fee i j D (N*M) y=N*fee i j D M y := by
  unfold fee
  split_ifs <;> (try simp only [reused,Full2754.Positive.reused]) <;> ring

theorem scaleChain (i j : ℕ) (D : Finset ℤ) (M N : ℚ) (o : Option Wide.Ticket) :
    chain i j D (N*M) o = fun y => N*chain i j D M o y := by
  funext y
  cases o <;> simp only [chain,scaleFee]

theorem positive (h : Full2754.InteriorClub p w U i j M)
    (a : reach p w U i j D) (nz : 0 ∉ D) : Full2754.Positive.InteriorClub p w U i j M := by
  refine ⟨h.first,h.width,h.low,?_,h.one⟩
  intro x hx
  obtain ⟨k,l,r,m⟩ := a x hx
  have ne : k ≠ 0 := fun eq => nz (eq ▸ l)
  exact ⟨k,lt_of_le_of_ne m.1 (Ne.symm ne),r,m.2.2⟩

theorem feeInput (h : Full2754.InteriorClub p w U i j M) (lo : 26 ≤ i)
    (a : reach p w U i j D) : Input p w U .pending (fee i j D M) := by
  have cover : ∀ v ∈ U,∃ x ∈ D,(p v).site (i+1+j)=Partial.target (frame w i) j x := by
    intro v hv
    obtain ⟨x,hx,_,m⟩ := a v hv
    exact ⟨x,hx,locate m.2.2⟩
  unfold fee
  by_cases nz : 0 ∈ D
  · simp only [if_pos nz]
    exact h.ticket lo cover
  simp only [if_neg nz]
  exact (positive h a nz).ticket lo cover

theorem fromClub (h : Club p w U i j M) :
    Full2754.InteriorClub p w U i j M := by
  refine ⟨h.first,h.width,h.low,?_,h.one⟩
  intro a ha
  obtain ⟨x,m,r⟩ := h.mark ha
  exact ⟨x,m.1,r,m.2.2⟩

theorem reaches {t : Wide.Ticket} {s : ℕ} (hit : ∀ a ∈ U,t.keeps s (p a) w) :
    reach p w U (s+t.d.val) t.j (options 8 t.j t.n) := by
  intro a ha
  obtain ⟨x,hx,eq⟩ := hit a ha
  obtain ⟨l,b⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have := size_pos t.j
  refine ⟨x,hx,by omega,l,by omega,?_⟩
  change (frame w (s+t.d.val)).atSite t.j ((p a).site (s+t.d.val+1+t.j)) (1024+x)
  rw [eq]
  exact atTarget ..

theorem chainInput (h : Full2754.InteriorClub p w U i j M) (lo : 28 ≤ i) (hi : i < 32)
    (a : reach p w U i j D) (o : Option Wide.Ticket)
    (hit : ∀ t,o=some t → ∀ x ∈ U,t.keeps 32 (p x) w) :
    Input p w U .pending (chain i j D M o) := by
  cases o with
  | none => exact feeInput h (by omega) a
  | some t =>
    have b := hit t rfl
    apply feeInput _ (by omega) (reaches b)
    apply fromClub
    simp only [fee,if_true]
    by_cases nz : 0 ∈ D
    · rw [if_pos nz]
      exact h.cross (J:=8) (n:=t.n) (by omega) (by omega) t.small (Subset.refl _) b
    rw [if_neg nz]
    exact (positive h a nz).cross (J:=8) (n:=t.n) (by omega) (by omega) t.small (Subset.refl _) b
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
