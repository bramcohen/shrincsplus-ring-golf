import Uniform2754ChainBinsLow
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group Uniform2754.ChainActive
open _root_.Alias29.Alphabet _root_.Alias29.Transform Uniform2754.Small.Packed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {I : Type} [Fintype I] [DecidableEq I]
def column (x c : ℕ) (r : Run) (a : ℕ) (j : Fin 4) :=
  max (if (r.atom 2).visit = j.val then c+1 else 0)
      (if Paths.select (r.atom 2) j then _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word x a) j.val + 1 else 0)

def raw (n c x : ℕ) (r : I → Run) (z : I → Fin n) :=
  (univ.filter fun y : Fin n => ∀ j : Fin 4,
    _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word x y.val) j.val < Dep.maximum (fun i (a : Fin n) => column x c (r i) a.val) z j).card

theorem outcome (b : ℕ) (r : I → Run) (z : I → Fin (Paths.radix b)) :
    Frame.outcome b r z = raw (Paths.radix b) (Paths.cap b) (Paths.lookup b) r z := by
  have off (y : Fin (Paths.radix b)) (j : Fin 4) :
      Paths.digitAt b y (4*b+j.val) = _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word (Paths.lookup b) y.val) j.val := by
    rw [Paths.digitAt,show (4*b+j.val)%4 = j.val by omega]
  have eq (i : I) (a : Fin (Paths.radix b)) :
      Paths.offerAt b ((r i).atom 2) a =
        column (Paths.lookup b) (Paths.cap b) (r i) a.val := by
    funext j
    simp only [Paths.offerAt,Paths.vec,off,column]
  unfold Frame.outcome admitted raw
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  simp only [Dep.maximum,eq,off]

def plainMenu (j : ℕ) (c : Kind) :=
  (if c = .center then rootRuns else
    Run.dark :: (activeRuns j false ++ activeRuns j true)).map Paired.Choice.plain

def recipe (n c x j : ℕ) (s : I → Kind) (i : ℕ) :=
  ∑ k : (a : I) → Slot (plainMenu j (s a)), let r := fun a => (plainMenu j (s a)).get (k a).val
    if population (fun a => output (r a)) .center = i then
      (∏ a, unitCost false false 0 (s a) (r a)) * (∑ z, raw n c x (fun a => (r a).run) z)
    else 0

theorem histEq (u b k m i : ℕ) :
    hist u b k m i = recipe (Paths.radix b) (Paths.cap b) (Paths.lookup b) (starts u b)
      (@sortKind k m) i := by
  unfold hist histAt
  simp_rw [outcome]
  rfl

def rowWidth (j : ℕ) := if j=2 then 32 else if j=3 then 64 else 16
def rowBlock (j : ℕ) := if j=0 then 0 else if j<4 then 1 else if j=4 then 2 else 8
def template (j k m i : ℕ) := hist (rowWidth j) (rowBlock j) k m i

theorem param (u b : ℕ) :
    let j := shape u b
    let c := rowBlock j
    Paths.radix b = Paths.radix c ∧ Paths.cap b = Paths.cap c ∧
    Paths.lookup b = Paths.lookup c ∧ starts u b = starts (rowWidth j) c := by
  intro j c
  by_cases h : b=0
  · subst b; exact ⟨rfl,rfl,rfl,rfl⟩
  by_cases t : b=1
  · subst b
    unfold c j shape Reentry.starts Uniform2754.Small.Packed.skip rowBlock rowWidth
    by_cases p : u = 16
    · subst u;exact ⟨rfl,rfl,rfl,rfl⟩
    by_cases q : u = 32
    · subst u;exact ⟨rfl,rfl,rfl,rfl⟩
    simp [p,q]
  have st : starts u b = 0 := by simp [starts,h,t]
  have skip : Uniform2754.Small.Packed.skip u b = 0 := st
  by_cases w : b<8
  · have jc : c = 2 := by simp [c,j,shape,w,skip,rowBlock]
    rw [jc,st]
    simp [Paths.radix,Paths.cap,Paths.lookup,h,t,w,show ¬b<2 by omega,starts]
  have jc : c = 8 := by simp [c,j,shape,w,rowBlock]
  rw [jc,st]
  simp [Paths.radix,Paths.cap,Paths.lookup,h,t,w,show ¬b<2 by omega,starts]

theorem shapeEq (u b k m i : ℕ) : hist u b k m i = template (shape u b) k m i := by
  obtain ⟨p,q,r,t⟩ := param u b
  rw [template,histEq,histEq,p,q,r,t]

theorem templates {H : Type} [Fintype H] [DecidableEq H] (lowTable : Low)
    (proof : ∀ j < 6, ∀ k m, k+m ≤ 8 → ∀ i ≤ k+m, template j k m i ≤ lowTable j k m i)
    (v : Bank) (u : ℕ) : LowMass H lowTable v u := by
  apply fromHist
  intro b _ k m h i hi
  rw [shapeEq]
  exact proof _ (by unfold shape;split <;> omega) k m h i hi
#print axioms templates
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
