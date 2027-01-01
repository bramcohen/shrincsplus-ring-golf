import SignLogInstalledGridIndex2752
import SignLogInstalledGridBridge2752

/-! Realize both Physical and freeData on one Carrier. Spare coordinates
supply the free words outside D without changing the readout on D. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open _root_.Alias29.U2752.Coupled (Cells fillFree)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section
variable {D F : Finset Query}

abbrev WordMap (F : Finset Query) := Cells F → BitVec 256

def swapCells (z : Tables D) (w : WordMap F) : Tables D × WordMap F :=
  (fun q => if h : q.val ∈ F then w ⟨q.val,h⟩ else z q,
   fun q => if h : q.val ∈ D then z ⟨q.val,h⟩ else w q)

theorem swap_twice (z : Tables D) (w : WordMap F) :
    swapCells (swapCells z w).1 (swapCells z w).2 = (z,w) := by
  apply Prod.ext
  · funext q
    by_cases h : q.val ∈ F <;> simp [swapCells,h,q.property]
  · funext q
    by_cases h : q.val ∈ D <;> simp [swapCells,h,q.property]

theorem swap_read (T : Hash) (z : Tables D) (w : WordMap F) (q : D) :
    fillFree T (swapCells z w).2 q.val = completeAt D F T z q.val := by
  by_cases h : q.val ∈ F <;> simp [swapCells,fillFree,completeAt,h,q.property]

variable {U : Type} [Fintype U] (free : U → Finset Query)

def width := ∏ u, Fintype.card (WordMap (free u))

theorem width_pos : 0 < width free := prod_pos fun _ _ => Fintype.card_pos

def splitAtCell (u : U) :
    Fin (width free) ≃ Fin (width free / Fintype.card (WordMap (free u))) × WordMap (free u) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.div_mul_cancel (dvd_prod_of_mem
      (fun t => Fintype.card (WordMap (free t))) (mem_univ u))).symm)

variable {M : ℕ} (splitter : ∀ u : U, Fin M ≃
  Fin (M / Fintype.card (WordMap (free u))) × WordMap (free u))

abbrev Extras (D : Finset Query) (M : ℕ) :=
  Σ u : U, Tables D × Fin (M / Fintype.card (WordMap (free u)))

def arrange (D : Finset Query) (N : ℕ) :
    (Σ e : Extras free D M, WordMap (free e.1) × (Fin N → BitVec 256)) ≃
      U × Tables D × Fin M × (Fin N → BitVec 256) where
  toFun t :=
    let swapped := swapCells t.1.2.1 t.2.1
    (t.1.1,swapped.1,(splitter t.1.1).symm (t.1.2.2,swapped.2),t.2.2)
  invFun x :=
    let q := splitter x.1 x.2.2.1
    let swapped := swapCells x.2.1 q.2
    ⟨⟨x.1,swapped.1,q.1⟩,swapped.2,x.2.2.2⟩
  left_inv := by
    rintro ⟨⟨u,z,r⟩,w,d⟩
    change WordMap (free u) at w
    dsimp only
    rw [(splitter u).apply_symm_apply,swap_twice z w]
  right_inv := by
    rintro ⟨u,z,m,d⟩
    simp only [swap_twice,Prod.mk.eta,Equiv.symm_apply_apply]
end

def fullGate {sz : Sizes} {K V : Type} (g : ReaderGateP sz K V)
    (z : WordMap (freeP g.fams g.Δ g.sk)) : ReaderGateP sz K V :=
  { g with
    T := fillFree g.T z
    place := by
      have gd := gate_disj4 g.U g.R g.Q g.zavail g.M g.hid g.vs g.fi g.vo g.un g.pl g.Δ g.rs g.us
      refine ((place_fill_iff g.fams g.Δ g.bg g.sk gd g.T (fun q _ => placed_fixed g q)
        (fillFree g.T z)).mpr ?_).1
      intro q off
      rw [placed_fixed g q,fillFree,dif_neg off] }

variable {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query} {R : Type}
    [Fintype R] (P : Template K V (eligible F T a D R))

abbrev Member (F : J → Failures) (T : Tags J Z) (a : Adversary SignerLog.sub.sizes)
    (D : Finset Query) (R : Type) := {e // eligible F T a D R e}

def Template.cells (i j : Half) (u : Member F T a D R) :=
  let g := P.gate u i j
  freeP g.fams g.Δ g.sk

def Template.block (t : Half × Half × Member F T a D R) :=
  P.cells t.1 t.2.1 t.2.2

abbrev Template.spare := Fin (width P.block)

theorem Template.hasSpare : Nonempty P.spare := Fin.pos_iff_nonempty.mp (width_pos P.block)

abbrev Template.aux := R × Tables D × P.spare

abbrev Template.space (n : ℕ) := Carrier T a D P.aux n

def Template.flatten (n : ℕ) :
    P.space n ≃ LocalPool (Rows T a D R) D n × P.spare where
  toFun w :=
    (((w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1.1),w.2.2.2.2.1.2.1,w.2.2.2.2.2),
      w.2.2.2.2.1.2.2)
  invFun x :=
    ((x.1.1).1,(x.1.1).2.1,(x.1.1).2.2.1,(x.1.1).2.2.2.1,
      ((x.1.1).2.2.2.2,x.1.2.1,x.2),x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def Template.link (n : ℕ) : (Member F T a D R × Tables D × P.spare × Tp n) ≃
    Live F T a D P.aux n where
  toFun t := ⟨(P.flatten n).symm ((t.1.val,t.2.1,t.2.2.2),t.2.2.1),t.1.property⟩
  invFun u :=
    let x := P.flatten n u.val
    (⟨x.1.1,u.property⟩,x.1.2.1,x.2,x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def Template.decode (i j : Half) (u : Member F T a D R) :=
  splitAtCell P.block (i,j,u)

variable (n : ℕ) (back : LocalPool (Rows T a D R) D n → Half → Half → Tables D)

def Template.expanded : Draw (P.space n) K V n D where
  usable := ready F T a D P.aux n
  layer u := P.layer ((P.link n).symm u).1
  tree u := P.tree ((P.link n).symm u).1
  labels u := P.labels ((P.link n).symm u).1
  suffix u := ((P.link n).symm u).2.2.2
  gate u i j :=
    let t := (P.link n).symm u
    fullGate (P.gate t.1 i j) (swapCells t.2.1 (P.decode i j t.1 t.2.2.1).2).2
  hd u i j := P.hd ((P.link n).symm u).1 i j
  hk u i j := P.hk ((P.link n).symm u).1 i j
  fallback w := back (P.flatten n w).1
  coins w := coinAt T a D R (P.flatten n w).1.1

theorem Template.before_eq (i j : Half) (w : P.space n) :
    (P.expanded n back).before w i j =
      (P.draw (coinAt T a D R) back).before (P.flatten n w).1 i j := by
  by_cases h : ready F T a D P.aux n w
  · have h₁ : (P.expanded n back).usable w := h
    have h₂ : (P.draw (coinAt T a D R) back).usable (P.flatten n w).1 := h
    rw [Draw.before, dif_pos h₁, Draw.before, dif_pos h₂]
    let t := (P.link n).symm ⟨w,h⟩
    funext q
    exact swap_read (P.gate t.1 i j).T t.2.1 (P.decode i j t.1 t.2.2.1).2 q
  · have h₁ : ¬ (P.expanded n back).usable w := h
    have h₂ : ¬ (P.draw (coinAt T a D R) back).usable (P.flatten n w).1 := h
    rw [Draw.before,dif_neg h₁,Draw.before,dif_neg h₂]
    rfl

def Template.fibres (i j : Half) : (P.expanded n back).freeData i j where
  Ext := Extras (P.cells i j) D (width P.block)
  free e := P.cells i j e.1
  outside e := (P.gate e.1 i j).T
  privateCoins e := coinAt T a D R e.1.val
  plan e := P.planned i j e.1 n
  point := (arrange (P.cells i j) (M := width P.block) (P.decode i j) D n).trans (P.link n)
  words := by
    rintro ⟨u,z,r⟩ ⟨w,d⟩
    let s := P.decode i j u
    change fillFree (P.gate u i j).T
      (swapCells (swapCells z w).1 (s (s.symm (r,(swapCells z w).2))).2).2 = _
    rw [s.apply_symm_apply]
    exact congrArg (fun t => fillFree (P.gate u i j).T t.2) (swap_twice z w)
  suffix _ _ := rfl
  fixed _ _ := rfl
  schedule := by
    intro e z
    let u := e.1
    let g := P.gate u i j
    change (sched (n := n) (schema (P.layer u)).service
      (N0 (P.layer u) (N1 g.fams)) (P.tree u) (P.labels u) (key i j)
      (uses_schema (schema (P.layer u)))).k = _
    rw [← P.hd u i j,← P.hk u i j]
    rfl

def Template.poolIndex (π : Equiv.Perm (LocalPool (Rows T a D R) D n)) :
    P.space n ≃ Pool a D (Tickets T.p × R × Tables D × Tp n × P.spare) :=
  (P.flatten n).trans ((Equiv.prodCongr π (Equiv.refl P.spare)).trans
    { toFun := fun x =>
        let b := x.1.1
        (b.2.1,b.2.2.1,b.2.2.2.1,b.1,b.2.2.2.2,x.1.2.1,x.1.2.2,x.2)
      invFun := fun t =>
        let k := t.2.2.2
        (((k.1,t.1,t.2.1,t.2.2.1,k.2.1),k.2.2.1,k.2.2.2.1),k.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

variable (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)
    {keys : ProbComp J} [Nonempty R]

theorem Template.realize (rep : T.Represents keys)
    (cap : P.room (coinAt T a D R) (originalAt T a D R σ sites) n) :
    ∃ b : LocalPool (Rows T a D R) D n → Half → Half → Tables D,
      Nonempty (∀ i j, Physical (P.expanded n b) a σ sites i j) := by
  have := tickets_pos T.p T.p_nn (leaves_one T rep)
  have := P.hasSpare
  have matchAt (i j : Half) := fillFallback (active (D := D) (N := n) (eligible F T a D R))
    (fun w => coinAt T a D R w.1) (P.placed i j)
    (fun w => originalAt T a D R σ sites w.1 i j) (cap i j)
  choose π hπ using matchAt
  let b := fun w i j => originalAt T a D R σ sites (π i j w).1 i j
  refine ⟨b,⟨fun i j => physicalOfPool _ a σ sites i j (P.poolIndex n (π i j)) ?_ ?_⟩⟩
  · intro w
    rw [P.before_eq]
    unfold Draw.before
    split
    · rename_i h
      exact ((hπ i j).2 ⟨(P.flatten n w).1,h⟩).symm
    · rfl
  · intro w
    exact ((hπ i j).1 (P.flatten n w).1).symm

theorem Template.carrierTransfer (Q : ℕ) (rep : T.Represents keys) (law : Laws keys F)
    (cap : P.room (coinAt T a D R) (originalAt T a D R σ sites) n)
    (domain : logDomain a ⊆ D) (complete : SignerLog.sub.Completeness)
    (covers : ∀ sk, footprint (liftM (SignerLog.sub.everyMessageSucceeds sk) :
      OracleComp World Bool) ⊆ D) :
    ∃ B : Draw (Carrier T a D P.aux n) K V n D,
      B.usable = ready F T a D P.aux n ∧
      Nonempty {w // B.usable w} ∧
      (Fintype.card {w // ¬ B.usable w} : ℚ) =
        lostMass F T * Fintype.card (Carrier T a D P.aux n) ∧
      Nonempty (∀ i j, Physical B a σ sites i j) ∧
      Nonempty (∀ i j, B.freeData i j) ∧
      logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean (B.score a Q)) := by
  have := P.hasSpare
  have := carrier_nonempty T a D P.aux n rep
  obtain ⟨b,⟨pm⟩⟩ := P.realize n σ sites rep cap
  exact ⟨P.expanded n b,rfl,ready_nonempty F T a D P.aux n rep law,
    carrier_count F T a D P.aux n rep,⟨pm⟩,⟨P.fibres n b⟩,
    (P.expanded n b).physical_transfer a σ sites Q pm (P.fibres n b) domain complete covers⟩

#print axioms swap_twice
#print axioms swap_read
#print axioms width_pos
#print axioms splitAtCell
#print axioms arrange
#print axioms fullGate
#print axioms Template.hasSpare
#print axioms Template.before_eq
#print axioms Template.fibres
#print axioms Template.realize
#print axioms Template.carrierTransfer
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
