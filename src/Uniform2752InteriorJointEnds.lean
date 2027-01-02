import Uniform2752InteriorJointDated
import Uniform2752InteriorBandEntryFit
import Uniform2752InteriorBandMixRows

/-! JointEnds2752. Exact guard terminals and first-date rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset Uniform2752InteriorBandFirstTerms
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def digit (G : ℕ → ℚ) (h : ℕ) : ℕ :=
  ((Finset.range 13).filter (fun c => index 11 c = h)).sup fun c =>
    ⌈G c * 2^200 / scale 11 c⌉₊

def terminalVec (G : ℕ → ℚ) : Vec :=
  (List.range 5).map (fun h => (digit G h, 0))

theorem readTerminal (G : ℕ → ℚ) (c : ℕ) :
    qat (qvec (terminalVec G)) (index 11 c) = ((digit G (index 11 c) : ℚ), 0) := by
  have small : index 11 c < 5 := by
    change min c 4 < 5
    omega
  simp only [qat, qvec, terminalVec]
  rw [List.getD_eq_getElem _ _ (by simpa using small),
    List.getElem_map, List.getElem_map, List.getElem_range]
  simp

theorem terminalOk (G : ℕ → ℚ) : Terminal (terminalVec G) G := by
  constructor
  · change 5 ≤ _
    simp [terminalVec]
  · intro c hc
    rw [readTerminal]
    have hd : 0 < scale 11 c := by unfold scale; positivity
    rw [mul_comm (scale 11 c)]
    apply (div_le_iff₀ hd).mp
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    exact Finset.le_sup (f := fun i => ⌈G i * 2^200 / scale 11 i⌉₊)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩)
  · intro c _
    rw [readTerminal]

theorem firstNat (v : Vec) (h : ℕ) :
    (qat (qvec v) h).1 = ((v.getD h (0,0)).1 : ℚ) := by
  simp only [qat, qvec, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases v[h]? <;> simp

theorem leastDigit {v : Vec} {G : ℕ → ℚ} (ok : Terminal v G) (h : ℕ) :
    (digit G h : ℚ) ≤ (qat (qvec v) h).1 := by
  rw [firstNat]
  apply Nat.cast_le.mpr
  unfold digit
  refine Finset.sup_le fun c hc => ?_
  obtain ⟨bound,eq⟩ := mem_filter.mp hc
  have full := ok.full c (by have := mem_range.mp bound; omega)
  rw [eq,firstNat,mul_comm (scale 11 c)] at full
  exact Nat.ceil_le.mpr ((div_le_iff₀ (show 0 < scale 11 c by unfold scale; positivity)).mpr full)

def before (b : ℕ) : ℕ := if b = 0 then 28 else if b = 1 then 18 else 12

def Rows (c : Case) (a : Data) (tab : ℕ → List (List ℕ)) : Prop :=
  ∀ x ∈ a.flags (c.2.2/4), x.mix = tab x.f ∧
    ∃ rows F cap, Uniform2752InteriorBandFirstTerms.firstTerms rows F cap
      (centers (c.2.2/4)) (before (c.2.2/4)) = some x.mix

def quote (tab : ℕ → List (List ℕ)) (f n d : ℕ) : ℚ :=
  (((tab f).getD n []).getD d 0 : ℕ) / (2^231 : ℚ)

theorem rowWidth (b : ℕ) {table : List (List ℕ)} {r : List (ℕ × List ℕ)}
    {F : Front} {cap : ℕ} (ok : firstTerms r F cap (centers b) (before b) = some table) :
    width b ≤ table.length := by
  have bound : min 28 (centers b) ≤ before b := by
    unfold before centers
    split_ifs <;> omega
  obtain ⟨_,_,_,atRow,_⟩ := first_lookup ok bound
  rw [min_eq_left (min_le_right 28 (centers b))] at atRow
  exact (List.getElem?_eq_some_iff.mp atRow).choose

def matrixBlock (c : Case) (a : Data) (b : ℕ) :=
  Uniform2752InteriorBandMatrix.toBlock mk (block c a b)

theorem atBlock (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (i : ℕ) (hi : i < 11) :
    (inputs k q c a).blocks[i]? = some (matrixBlock c a (10-i)) := by
  have rev : (List.range 11).reverse[i]? = some (10-i) := by
    interval_cases i <;> rfl
  simp only [inputs, List.getElem?_map, rev, Option.map_some, matrixBlock]

theorem firstShape {c : Case} {a : Data} {tab : ℕ → List (List ℕ)} (h : Rows c a tab)
    (b : ℕ) (fst : (matrixBlock c a b).first = true)
    (fi : FlagIn) (hf : fi ∈ (matrixBlock c a b).flags) :
    fi.mix = tab fi.f ∧ width b ≤ fi.mix.length := by
  change decide (b = c.2.2/4) = true at fst
  have eq : b = c.2.2/4 := of_decide_eq_true fst
  subst b
  simp only [matrixBlock, Uniform2752InteriorBandMatrix.toBlock, block] at hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨same,r,F,cap,ok⟩ := h x hx
  simpa only [flagSrc, if_true] using And.intro same (rowWidth _ ok)

theorem mixPaid (k : Fin 3) (q : ℕ) (c : Case) (a : Data)
    {tab : ℕ → List (List ℕ)} (h : Rows c a tab) :
    MixFit (inputs k q c a).front (inputs k q c a).blocks (quote tab) := by
  intro B hb fst fi hf n d
  simp only [inputs] at hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  have same := (firstShape h b fst fi hf).1
  rw [same]
  exact le_rfl

theorem ends (k : Fin 3) (q : ℕ) (c : Case) (a : Data)
    {tab : ℕ → List (List ℕ)} (h : Rows c a tab) (G : ℕ → ℕ → ℚ)
    (t0 : a.T0 = terminalVec (G 0)) (t4 : a.T4 = terminalVec (G 4)) :
    Ends (16*2^k.val) q (inputs k q c a) G := by
  constructor
  · simp [inputs]
  · intro i B hb fst fi hf
    have atB : (inputs k q c a).blocks[i]? = some B := hb
    have hi : i < 11 := by
      have e := (List.getElem?_eq_some_iff.mp atB).choose
      simpa [inputs] using e
    rw [atBlock k q c a i hi] at atB
    have eq := Option.some.inj atB
    subst B
    exact (firstShape h (10-i) fst fi hf).2
  · exact initial k q c a
  · change Terminal a.T0 (G 0)
    rw [t0]
    exact terminalOk _
  · change Terminal a.T4 (G 4)
    rw [t4]
    exact terminalOk _

#print axioms readTerminal
#print axioms terminalOk
#print axioms firstNat
#print axioms leastDigit
#print axioms rowWidth
#print axioms atBlock
#print axioms firstShape
#print axioms mixPaid
#print axioms ends
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
