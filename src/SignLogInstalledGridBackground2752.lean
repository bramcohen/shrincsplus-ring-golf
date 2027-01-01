import SignLogInstalledGridCapacity2752
import Uniform2752CoupledInstall

/-! Install the actual raw packets over an ordinary reader record. The
packets are neither prescribed deep operands nor gated addresses. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.Images.FieldTree (packHdr0)
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (Address request unpackCoefficients install RawTable select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section
variable {E I V H : Type} {live : E → Prop}

structure Words (E I V : Type) (live : E → Prop) where
  read : E → I → V
  set : E → (I → V) → E
  read_set : ∀ e z, read (set e z) = z
  restore : ∀ e z, set (set e z) (read e) = e
  stays : ∀ e z, live e → live (set e z)

def chooseAt (p : I → Prop) (x y : I → V) : I → V :=
  fun i => if p i then y i else x i

theorem choose_cancel (p : I → Prop) (x y : I → V) :
    chooseAt p (chooseAt p x y) (chooseAt p y x) = x := by
  funext i
  by_cases h : p i <;> simp [chooseAt, h]

variable (W : Words E I V live) (mask : {e // live e} → I → Prop)

def Words.change (u : {e // live e}) (z : I → V) : {e // live e} :=
  ⟨W.set u.val (chooseAt (mask u) (W.read u.val) z), W.stays _ _ u.property⟩

def Words.localMask : Prop :=
  ∀ (u : {e // live e}) (z : I → V), (∀ i, ¬ mask u i → z i = W.read u.val i) →
    mask ⟨W.set u.val z, W.stays _ _ u.property⟩ = mask u

theorem Words.same (locality : W.localMask mask) (u : {e // live e}) (z : I → V) :
    mask (W.change mask u z) = mask u :=
  locality u _ (fun _ hi => if_neg hi)

def Words.turn (x : {e // live e} × (I → V)) : {e // live e} × (I → V) :=
  (W.change mask x.1 x.2, chooseAt (mask x.1) x.2 (W.read x.1.val))

theorem Words.twice (locality : W.localMask mask) : Function.Involutive (W.turn mask) := by
  rintro ⟨u,z⟩
  let v := W.change mask u z
  have m : mask v = mask u := W.same mask locality u z
  have r : W.read v.val = chooseAt (mask u) (W.read u.val) z := W.read_set _ _
  apply Prod.ext
  · apply Subtype.ext
    change W.set v.val (chooseAt (mask v) (W.read v.val)
      (chooseAt (mask u) z (W.read u.val))) = u.val
    rw [m, r, choose_cancel]
    exact W.restore _ _
  · change chooseAt (mask v) (chooseAt (mask u) z (W.read u.val)) (W.read v.val) = z
    rw [m, r, choose_cancel]

variable [Fintype E] [Fintype H] [Fintype I] [Fintype V] {C : Type}
    [DecidableEq C] [DecidableEq I] [DecidableEq V]

theorem Words.room (locality : W.localMask mask) (coin : E → C)
    (orig : E → I → V) (placed : {e // live e} → (I → V) → I → V)
    (private_eq : ∀ e z, coin (W.set e z) = coin e)
    (readout : ∀ u z, orig (W.change mask u z).val = placed u z) (y : C × (I → V)) :
    Fintype.card {u : {w : E × (I → V) × H // live w.1} //
      (coin u.val.1,placed ⟨u.val.1,u.property⟩ u.val.2.1) = y} ≤
      Fintype.card {w : E × (I → V) × H // (coin w.1,orig w.1) = y} := by
  let X := {u : {w : E × (I → V) × H // live w.1} //
      (coin u.val.1,placed ⟨u.val.1,u.property⟩ u.val.2.1) = y}
  let Y := {w : E × (I → V) × H // (coin w.1,orig w.1) = y}
  let f : X → Y := fun u =>
    let v : {e // live e} := ⟨u.val.val.1,u.val.property⟩
    let z := u.val.val.2.1
    let t := W.turn mask (v,z)
    ⟨(t.1.val,t.2,u.val.val.2.2), (Prod.ext (private_eq _ _) (readout v z)).trans u.property⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨⟨e,z,d⟩,he⟩,a⟩ ⟨⟨⟨e',z',d'⟩,he'⟩,b⟩ eq
  have h := congrArg Subtype.val eq
  have same : W.turn mask (⟨e,he⟩,z) = W.turn mask (⟨e',he'⟩,z') :=
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun w => w.2.1) h)
  have back := (W.twice mask locality).injective same
  exact Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun w => w.1.val) back)
    (Prod.ext (congrArg Prod.snd back) (congrArg (fun w => w.2.2) h))))
end

theorem request_low (sd : BitVec 128) (b : Address) :
    (request sd b).2.toNat % 256 = 1 := by
  have e : (request sd b).2.toNat =
      (packHdr0 1 (if false = true then 1 else 0) b.1.1.val b.1.2.2.val b.2.val 0 0).toNat +
      (BitVec.ofNat 64 b.1.2.1.val).toNat * 2^64 + sd.toNat * 2^128 :=
    wirePrf_toNat false b.1.1.val b.1.2.1.val b.1.2.2.val b.2.val sd
  have h := (hdr_low (if false = true then 1 else 0) b.1.1.val b.1.2.2.val b.2.val).1
  omega

section Install
variable {sz : Sizes} {K V : Type}

/-- A single ordinary reader record before choosing the secret halves.
There is no per-key table, placement or independent background input. -/
structure Ordinary (sz : Sizes) (K V : Type) where
  Δ : Deep sz K
  allSites : AllSites Δ
  Q : QData
  zavail : History sz → Loc → Bool
  M : MData V
  hid : History sz → V → Prop
  vs : VarSel M
  fi : FixedIn M
  vo : ValOut M
  un : UniqueM M
  R : RData
  U : UData sz
  pl : PhysLive U
  rs : RecShape R
  us : UpShape U
  other : Δ.other = gateOther (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ.bg
  deep : Prescribed Δ Δ.bg
  gates : TableWord (fams4 (K := K) U R Q zavail M hid vs fi vo un pl) Δ.bg

variable (O : Ordinary sz K V)

abbrev Ordinary.families := fams4 (K := K) O.U O.R O.Q O.zavail O.M O.hid
  O.vs O.fi O.vo O.un O.pl

variable (D : Finset Query) (sd : BitVec 128) (cover : ∀ b, request sd b ∈ D)
  (r : RawTable) (sk : SecretKey)

def Ordinary.table (q : Query) : BitVec 256 :=
  if h : q ∈ D then install sd D cover r (fun e => O.Δ.bg e.val) ⟨q,h⟩ else O.Δ.bg q

theorem Ordinary.off (q : Query) (miss : ¬ ∃ b, request sd b = q) :
    O.table D sd cover r q = O.Δ.bg q := by
  unfold Ordinary.table
  split
  · rename_i h
    exact untouched sd D cover r _ ⟨q,h⟩ (not_exists.mp miss)
  · rfl

theorem Ordinary.placed (high : sd.toNat = sk.toNat / 2^128) :
    Place O.families O.Δ O.Δ.bg sk (O.table D sd cover r) := by
  have disj := gate_disj4 O.U O.R O.Q O.zavail O.M O.hid O.vs O.fi O.vo O.un O.pl O.Δ O.rs O.us
  refine ⟨?_,?_,?_⟩
  · intro q c hc ns gen
    refine (O.off D sd cover r q ?_).trans (O.deep q c hc ns gen)
    rintro ⟨b,rfl⟩
    have lo := deep_low c
    rw [(deepAt_some O.Δ hc).2.2,request_low] at lo
    contradiction
  · intro q s hs ps
    refine (O.off D sd cover r q ?_).trans (O.gates q s hs ps)
    rintro ⟨b,rfl⟩
    apply (disj _ s hs).2
    rcases request_gen sk sd b high with h | h
    · exact .inl h.1
    · exact .inr h.2.1
  · intro q _ _ ng
    apply O.off
    rintro ⟨b,rfl⟩
    exact ng (request_gen sk sd b high)

def Ordinary.gateAtKey (high : sd.toNat = sk.toNat / 2^128) : ReaderGateP sz K V where
  Δ := O.Δ
  allSites := O.allSites
  Q := O.Q
  zavail := O.zavail
  M := O.M
  hid := O.hid
  vs := O.vs
  fi := O.fi
  vo := O.vo
  un := O.un
  R := O.R
  U := O.U
  pl := O.pl
  bg := O.Δ.bg
  T := O.table D sd cover r
  sk := sk
  ho := O.other
  hb := rfl
  rs := O.rs
  us := O.us
  place := O.placed D sd cover r sk high

end Install

section Source

variable {J Z : Type} [Fintype Z] [DecidableEq J]
    (F : J → Failures) (T : Tags J Z)
    (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type)

def ordinaryWords : Words (Rows T a D R) D (BitVec 256) (eligible F T a D R) where
  read e := e.2.2.1
  set e z := (e.1,e.2.1,z,e.2.2.2)
  read_set _ _ := rfl
  restore _ _ := rfl
  stays _ _ h := h

/-- Transported ordinary background table `tab : M → Tables D` on eligible members
(no global default instance; instantiate via `matchedMemberTab2752` at `(π u.val).2.2.1`). -/
class MemberTab (M : Type) (D : Finset Query) where
  tab : M → Tables D

structure Background (K V : Type) [MemberTab {e // eligible F T a D R e} D] where
  recordAt : {e // eligible F T a D R e} → Ordinary SignerLog.sub.sizes K V
  agree : ∀ u, (fun q : D => (recordAt u).Δ.bg q.val) = MemberTab.tab u
  tree : {e // eligible F T a D R e} → Raw SignerLog.sub.sizes Bool
  labels : {e // eligible F T a D R e} → K × Coord → Label

variable {F T a D R} {K V : Type} [MemberTab {e // eligible F T a D R e} D]
    (G : Background F T a D R K V)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk b, request (σ sk) b ∈ D)
    (high : ∀ sk, (σ sk).toNat = sk.toNat / 2^128)

def Background.template : Template K V (eligible F T a D R) where
  layer u := (G.recordAt u).Δ
  tree := G.tree
  labels := G.labels
  gate u i j := (G.recordAt u).gateAtKey D (σ (key i j)) (sites (key i j))
    u.val.2.1.1 (key i j) (high (key i j))
  hd _ _ _ := rfl
  hk _ _ _ := rfl

variable (i j : Half)

theorem Background.fixed (htab : ∀ u : {e // eligible F T a D R e}, MemberTab.tab u = u.val.2.2.1)
    (u : {e // eligible F T a D R e}) :
    (G.template σ sites high).fixedTable i j D u =
      originalAt T a D R σ sites u.val i j := by
  funext x
  change (G.recordAt u).table D (σ (key i j)) (sites (key i j)) u.val.2.1.1 x.val = _
  rw [Ordinary.table, dif_pos x.property, G.agree u, htab u]
  rfl

theorem Background.unmasked (u : {e // eligible F T a D R e}) (b : Address) :
    ¬ (G.template σ sites high).mask i j D u
      (select (σ (key i j)) D (sites (key i j)) b) := by
  intro h
  let g := (G.template σ sites high).gate u i j
  change (select (σ (key i j)) D (sites (key i j)) b).val ∈ freeP g.fams g.Δ g.sk at h
  exact (mem_filter.mp h).2 (request_gen (key i j) _ b (high (key i j)))

theorem Background.changed (htab : ∀ u : {e // eligible F T a D R e}, MemberTab.tab u = u.val.2.2.1)
    (u : {e // eligible F T a D R e}) (z : Tables D) :
    let P := G.template σ sites high
    let W := ordinaryWords F T a D R
    originalAt T a D R σ sites (W.change (P.mask i j D) u z).val i j =
      overlay (P.mask i j D u) (P.fixedTable i j D u) z := by
  intro P W
  have fixed : P.fixedTable i j D u = originalAt T a D R σ sites u.val i j :=
    G.fixed σ sites high i j htab u
  rw [fixed]
  let sk := key i j
  let write := install (σ sk) D (sites sk) u.val.2.1.1
  let p := P.mask i j D u
  let y := MemberTab.tab u
  have hy : y = u.val.2.2.1 := htab u
  change write (chooseAt p u.val.2.2.1 z) = overlay p (write u.val.2.2.1) z
  rw [← hy]
  funext e
  have skip (b : Address) : ¬ p (select (σ sk) D (sites sk) b) :=
    G.unmasked σ sites high i j u b
  by_cases hit : ∃ b, request (σ sk) b = e.val
  · obtain ⟨b,hb⟩ := hit
    have he : select (σ sk) D (sites sk) b = e := Subtype.ext hb
    have same := gather_bij.1
      ((read_installed (σ sk) D (sites sk) u.val.2.1.1 (chooseAt p y z)).trans
        (read_installed (σ sk) D (sites sk) u.val.2.1.1 y).symm)
    rw [← he, overlay, if_neg (skip b)]
    exact congrFun same b
  · have eq (t : Tables D) : write t e = t e :=
      untouched (σ sk) D (sites sk) u.val.2.1.1 t e (not_exists.mp hit)
    rw [eq, overlay, eq]
    by_cases h : p e <;> simp [chooseAt,h]

variable [Fintype R]

theorem Background.room (N : ℕ)
    (htab : ∀ u : {e // eligible F T a D R e}, MemberTab.tab u = u.val.2.2.1)
    (loc : ∀ i j, (ordinaryWords F T a D R).localMask
      ((G.template σ sites high).mask i j D)) :
    (G.template σ sites high).room (coinAt T a D R) (originalAt T a D R σ sites) N := by
  intro b c y
  let P := G.template σ sites high
  have h := (ordinaryWords F T a D R).room (H := Tp N) (P.mask b c D) (loc b c)
    (coinAt T a D R) (fun e => originalAt T a D R σ sites e b c)
    (fun u => overlay (P.mask b c D u) (P.fixedTable b c D u))
    (fun _ _ => rfl) (G.changed σ sites high b c htab) y
  refine le_trans ?_ h
  apply le_of_eq
  apply Fintype.card_congr
  refine (Equiv.refl _).subtypeEquiv ?_
  intro u
  rw [Template.overlay_eq]
  rfl

#print axioms request_low
#print axioms Ordinary.off
#print axioms Ordinary.placed
#print axioms Ordinary.gateAtKey
#print axioms Words.twice
#print axioms Words.room
#print axioms Background.template
#print axioms Background.fixed
#print axioms Background.unmasked
#print axioms Background.changed
#print axioms Background.room
end Source
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
