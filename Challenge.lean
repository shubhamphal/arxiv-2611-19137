module

public import Mathlib.LinearAlgebra.RootSystem.Base

@[expose] public section

namespace Arxiv261119137

noncomputable def coweightAct {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (w : P.weylGroup) (y : N) : N :=
  (w⁻¹).1.toHom.coweightMap y

def IsCoweight {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (y : N) : Prop :=
  ∀ i : ι, ∃ k : ℤ, P.toLinearMap (P.root i) y = (k : R)

def IsCorootLattice {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (y : N) : Prop :=
  y ∈ AddSubgroup.closure (Set.range P.coroot)

def CorootDomLe {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)
    (y₁ y₂ : N) : Prop :=
  y₂ - y₁ ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι))

def IsDominantCoweight {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base) (y : N) : Prop :=
  IsCoweight P y ∧
    ∀ s ∈ b.support, ∀ k : ℤ, P.toLinearMap (P.root s) y = (k : R) → 0 ≤ k

def IsShrunkenRegular {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (y : N) : Prop :=
  ∀ i : ι, b.IsPos i →
    P.toLinearMap (P.root i) y ≠ 0 ∧ P.toLinearMap (P.root i) y ≠ 1

noncomputable def sphLength {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (w : P.weylGroup) : ℕ :=
  (@Finset.filter ι
    (fun i => b.IsPos i ∧ ¬ b.IsPos ((w⁻¹).1.toHom.indexEquiv i))
    (Classical.decPred _) Finset.univ).card

noncomputable def twoRhoPair {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) (i : ι) : ℤ :=
  ∑ j ∈ @Finset.filter ι (fun j => b.IsPos j) (Classical.decPred _) Finset.univ,
    P.pairingIn ℤ j i

def IsQBGEdge {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) : Prop :=
  ∃ i : ι, b.IsPos i ∧ v = u * RootPairing.weylGroup.ofIdx P i ∧
    (sphLength P b v = sphLength P b u + 1 ∨
      (sphLength P b v : ℤ) = (sphLength P b u : ℤ) - twoRhoPair P b i + 1)

def IsQBGEdgeWeight {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) (wt : N) : Prop :=
  ∃ i : ι, b.IsPos i ∧ v = u * RootPairing.weylGroup.ofIdx P i ∧
    ((sphLength P b v = sphLength P b u + 1 ∧ wt = 0) ∨
      ((sphLength P b v : ℤ) = (sphLength P b u : ℤ) - twoRhoPair P b i + 1 ∧
        wt = P.coroot i))

def IsQBGPath {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) (path : List P.weylGroup) : Prop :=
  path.head? = some u ∧ path.getLast? = some v ∧ path.IsChain (IsQBGEdge P b)

def IsShortestQBGPath {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) (path : List P.weylGroup) : Prop :=
  IsQBGPath P b u v path ∧
    ∀ q : List P.weylGroup, IsQBGPath P b u v q → path.length ≤ q.length

def IsQBGPathWeight {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) :
    List P.weylGroup → N → Prop
  | [], wt => wt = 0
  | [_], wt => wt = 0
  | u :: v :: rest, wt =>
      ∃ e tail : N, IsQBGEdgeWeight P b u v e ∧
        IsQBGPathWeight P b (v :: rest) tail ∧ wt = e + tail

structure ExtAffineWeyl {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) where
  /-- Translation coweight `lam in Q^v` of `t^lam w`. -/
  trans : N
  /-- Proof that `trans` lies in the coweight lattice `Q^v`. -/
  trans_coweight : IsCoweight P trans
  /-- Spherical direction `w in W_0` of `t^lam w`. -/
  dir : P.weylGroup

noncomputable def extMul {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (x y : ExtAffineWeyl P) : ExtAffineWeyl P where
  trans := x.trans + coweightAct P x.dir y.trans
  trans_coweight i :=
    Exists.elim (x.trans_coweight i) (fun k₁ hk₁ =>
      Exists.elim (y.trans_coweight ((x.dir⁻¹).1.toHom.indexEquiv i)) (fun k₂ hk₂ =>
        ⟨k₁ + k₂,
          (map_add (P.toLinearMap (P.root i)) x.trans (coweightAct P x.dir y.trans)).trans
            ((congrArg₂ (· + ·) hk₁
              ((Eq.symm (congrArg (fun f : M →ₗ[R] R => f (P.root i))
                (RootPairing.Hom.weight_coweight_transpose_apply P P y.trans
                  (x.dir⁻¹).1.toHom))).trans
                ((congrArg (fun m => P.toLinearMap m y.trans)
                  (RootPairing.Hom.root_weightMap_apply P P i (x.dir⁻¹).1.toHom)).trans
                  hk₂))).trans
              (Int.cast_add k₁ k₂).symm)⟩))
  dir := x.dir * y.dir

noncomputable def extOne {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) : ExtAffineWeyl P where
  trans := 0
  trans_coweight i := ⟨0, (map_zero (P.toLinearMap (P.root i))).trans Int.cast_zero.symm⟩
  dir := 1

noncomputable def affRefl {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]
    (i : ι) (k : ℤ) : ExtAffineWeyl P where
  trans := k • P.coroot i
  trans_coweight j :=
    ⟨k * P.pairingIn ℤ j i,
      (map_zsmul (P.toLinearMap (P.root j)) k (P.coroot i)).trans
        ((congrArg (k • ·) (P.algebraMap_pairingIn ℤ j i).symm).trans
          ((zsmul_eq_mul (P.pairingIn ℤ j i : R) k).trans
            (Int.cast_mul k (P.pairingIn ℤ j i)).symm))⟩
  dir := RootPairing.weylGroup.ofIdx P i

noncomputable def extLength {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (x : ExtAffineWeyl P) : ℕ :=
  ∑ i ∈ @Finset.filter ι (fun i => b.IsPos i) (Classical.decPred _) Finset.univ,
    @ite ℕ (b.IsPos ((x.dir⁻¹).1.toHom.indexEquiv i)) (Classical.propDecidable _)
      (Classical.choose (x.trans_coweight i)).natAbs
      (Classical.choose (x.trans_coweight i) - 1).natAbs

def IsHighestRoot {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (θ : ι) : Prop :=
  b.IsPos θ ∧
    ∀ i : ι, b.IsPos i →
      P.root θ - P.root i ∈ AddSubmonoid.closure (P.root '' (b.support : Set ι))

def IsSimpleAffRefl {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (r : ExtAffineWeyl P) : Prop :=
  (∃ s ∈ b.support, r = affRefl P s 0) ∨
    (∃ θ : ι, IsHighestRoot P b θ ∧ r = affRefl P θ 1)

def IsReducedExtExpr {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (x : ExtAffineWeyl P) (word : List (ExtAffineWeyl P)) (ω : ExtAffineWeyl P) : Prop :=
  (∀ r ∈ word, IsSimpleAffRefl P b r) ∧
    word.length = extLength P b x ∧
    extLength P b ω = 0 ∧
    word.foldr (extMul P) ω = x

def ExtBruhatLe {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (x y : ExtAffineWeyl P) : Prop :=
  ∀ (word : List (ExtAffineWeyl P)) (ω : ExtAffineWeyl P),
    IsReducedExtExpr P b y word ω →
      ∃ sub : List (ExtAffineWeyl P),
        List.Sublist sub word ∧ sub.foldr (extMul P) ω = x

def ExtBruhatCovers {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (x y : ExtAffineWeyl P) : Prop :=
  ExtBruhatLe P b x y ∧ x ≠ y ∧
    ∀ z : ExtAffineWeyl P, ExtBruhatLe P b x z → ExtBruhatLe P b z y → z = x ∨ z = y

def IsQBGEdgeRefl {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) (r : ExtAffineWeyl P) : Prop :=
  ∃ i : ι, b.IsPos i ∧ v = u * RootPairing.weylGroup.ofIdx P i ∧
    ((sphLength P b v = sphLength P b u + 1 ∧
        r = affRefl P (u.1.toHom.indexEquiv i) 0) ∨
      ((sphLength P b v : ℤ) = (sphLength P b u : ℤ) - twoRhoPair P b i + 1 ∧
        r = affRefl P
          (P.reflectionPerm (u.1.toHom.indexEquiv i) (u.1.toHom.indexEquiv i)) 1))

def IsQBGPathRefl {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) :
    List P.weylGroup → ExtAffineWeyl P → Prop
  | [], g => g = extOne P
  | [_], g => g = extOne P
  | u :: v :: rest, g =>
      ∃ r tail : ExtAffineWeyl P, IsQBGEdgeRefl P b u v r ∧
        IsQBGPathRefl P b (v :: rest) tail ∧ g = extMul P r tail

def IsQBGPairRefl {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (u v : P.weylGroup) (g : ExtAffineWeyl P) : Prop :=
  ∃ path : List P.weylGroup,
    IsShortestQBGPath P b u v path ∧ IsQBGPathRefl P b path g

def IsGate {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (lam : N) (x : ExtAffineWeyl P) : Prop :=
  x.trans = lam ∧
    ∀ y : ExtAffineWeyl P, y.trans = lam → extLength P b x ≤ extLength P b y

def IsOppGate {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (lam : N) (x : ExtAffineWeyl P) : Prop :=
  x.trans = lam ∧
    ∀ y : ExtAffineWeyl P, y.trans = lam → extLength P b y ≤ extLength P b x

def IsGateChamber {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (lam : N) (u : P.weylGroup) : Prop :=
  IsDominantCoweight P b (coweightAct P u⁻¹ lam) ∧
    ∀ v : P.weylGroup, IsDominantCoweight P b (coweightAct P v⁻¹ lam) →
      sphLength P b u ≤ sphLength P b v

def IwahoriLe {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam lam' : N) : Prop :=
  ∃ x x' : ExtAffineWeyl P,
    IsGate P b lam x ∧ IsGate P b lam' x' ∧ ExtBruhatLe P b x x'

def IwahoriCovers {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam lam' : N) : Prop :=
  IwahoriLe P b lam lam' ∧ lam ≠ lam' ∧
    ∀ mu : N, IwahoriLe P b lam mu → IwahoriLe P b mu lam' → mu = lam ∨ mu = lam'

noncomputable def extAct {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (g : ExtAffineWeyl P) (y : N) : N :=
  g.trans + coweightAct P g.dir y

noncomputable def extInv {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (x : ExtAffineWeyl P) : ExtAffineWeyl P where
  trans := -(coweightAct P x.dir⁻¹ x.trans)
  trans_coweight i :=
    Exists.elim (x.trans_coweight (x.dir.1.toHom.indexEquiv i)) (fun k hk =>
      ⟨-k,
        (map_neg (P.toLinearMap (P.root i)) (coweightAct P x.dir⁻¹ x.trans)).trans
          ((congrArg Neg.neg
            ((Eq.symm (congrArg (fun f : M →ₗ[R] R => f (P.root i))
              (RootPairing.Hom.weight_coweight_transpose_apply P P x.trans
                (x.dir⁻¹⁻¹).1.toHom))).trans
              ((congrArg (fun m => P.toLinearMap m x.trans)
                (RootPairing.Hom.root_weightMap_apply P P i (x.dir⁻¹⁻¹).1.toHom)).trans
                ((congrArg (fun g : P.weylGroup =>
                  P.toLinearMap (P.root (g.1.toHom.indexEquiv i)) x.trans)
                    (inv_inv x.dir)).trans hk)))).trans
            (Int.cast_neg k).symm)⟩)
  dir := x.dir⁻¹

def IsLengthPositive {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (b : P.Base) (x : ExtAffineWeyl P) (v : P.weylGroup) : Prop :=
  ∀ i : ι, b.IsPos i →
    ∀ k : ℤ,
      P.toLinearMap (P.root ((x.dir * v).1.toHom.indexEquiv i)) x.trans = (k : R) →
        0 ≤ k +
          (@ite ℤ (b.IsPos (v.1.toHom.indexEquiv i)) (Classical.propDecidable _) 1 0) -
          (@ite ℤ (b.IsPos ((x.dir * v).1.toHom.indexEquiv i))
            (Classical.propDecidable _) 1 0)

def IsLowerCorner {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam' : N) (u : P.weylGroup) (corner : N) : Prop :=
  ∃ x' g : ExtAffineWeyl P,
    IsOppGate P b lam' x' ∧ IsQBGPairRefl P b u x'.dir g ∧ corner = extAct P g lam'

def IsLowerCornerElem {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam' : N) (u : P.weylGroup) (xu : ExtAffineWeyl P) : Prop :=
  ∃ x' g : ExtAffineWeyl P,
    IsOppGate P b lam' x' ∧ IsQBGPairRefl P b u x'.dir g ∧ xu = extMul P g x'

def IsUpperCorner {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam : N) (u' : P.weylGroup) (corner : N) : Prop :=
  ∃ (u : P.weylGroup) (g : ExtAffineWeyl P),
    IsGateChamber P b lam u ∧ IsQBGPairRefl P b u u' g ∧
      corner = extAct P (extInv P g) lam

def IsUpperCornerElem {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base)
    (lam : N) (u' : P.weylGroup) (xu' : ExtAffineWeyl P) : Prop :=
  ∃ (u : P.weylGroup) (x g : ExtAffineWeyl P),
    IsGateChamber P b lam u ∧ IsGate P b lam x ∧ IsQBGPairRefl P b u u' g ∧
      xu' = extMul P (extInv P g) x

def Conjecture446Part2 {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) : Prop :=
  ∀ (lam' : N), IsCoweight P lam' →
    ∀ (x' : ExtAffineWeyl P), IsOppGate P b lam' x' →
      ∀ (u : P.weylGroup) (path : List P.weylGroup),
        IsShortestQBGPath P b u x'.dir path →
          path.IsChain (fun v₁ v₂ =>
            ∀ c₁ c₂ : N, IsLowerCorner P b lam' v₁ c₁ → IsLowerCorner P b lam' v₂ c₂ →
              IwahoriLe P b c₁ c₂ ∧ (IwahoriCovers P b c₁ c₂ ∨ c₁ = c₂))

def Conjecture469Part1 {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) : Prop :=
  ∀ (lam : N), IsCoweight P lam →
    ∀ (u u' : P.weylGroup), IsGateChamber P b lam u →
      ∀ (path : List P.weylGroup), IsShortestQBGPath P b u u' path →
        path.IsChain (fun v₁ v₂ =>
          ∀ y₁ y₂ : ExtAffineWeyl P,
            IsUpperCornerElem P b lam v₁ y₁ → IsUpperCornerElem P b lam v₂ y₂ →
              ExtBruhatCovers P b y₁ y₂)

def Conjecture469Part2 {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) : Prop :=
  ∀ (lam : N), IsCoweight P lam →
    ∀ (u u' : P.weylGroup), IsGateChamber P b lam u →
      ∀ (path : List P.weylGroup), IsShortestQBGPath P b u u' path →
        path.IsChain (fun v₁ v₂ =>
          ∀ c₁ c₂ : N, IsUpperCorner P b lam v₁ c₁ → IsUpperCorner P b lam v₂ c₂ →
            IwahoriLe P b c₁ c₂ ∧ (IwahoriCovers P b c₁ c₂ ∨ c₁ = c₂))

theorem qbg_shortest_path_weight_and_refl {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (u v : P.weylGroup) :
    ∃ (wt : N) (g : ExtAffineWeyl P),
      IsCoweight P wt ∧ CorootDomLe P b 0 wt ∧
      (∃ path : List P.weylGroup,
        IsShortestQBGPath P b u v path ∧ IsQBGPathWeight P b path wt) ∧
      (∀ (path : List P.weylGroup) (wt' : N),
        IsQBGPath P b u v path → IsQBGPathWeight P b path wt' →
        CorootDomLe P b wt wt' ∧ (wt' = wt ↔ IsShortestQBGPath P b u v path)) ∧
      IsQBGPairRefl P b u v g ∧
      g.trans = -(coweightAct P u wt) ∧ g.dir = u * v⁻¹ ∧
      (∀ path : List P.weylGroup,
        IsShortestQBGPath P b u v path → IsQBGPathRefl P b path g) ∧
      (∀ g' : ExtAffineWeyl P, IsQBGPairRefl P b u v g' → g' = g) := by sorry

theorem qbg_weight_simple_pairing_le {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (u v : P.weylGroup) {s : ι} (hs : s ∈ b.support)
    (hasc : sphLength P b u < sphLength P b (u * RootPairing.weylGroup.ofIdx P s))
    {p₁ p₂ : List P.weylGroup} {wt₁ wt₂ : N}
    (hp₁ : IsShortestQBGPath P b u v p₁) (hwt₁ : IsQBGPathWeight P b p₁ wt₁)
    (hp₂ : IsShortestQBGPath P b (u * RootPairing.weylGroup.ofIdx P s) v p₂)
    (hwt₂ : IsQBGPathWeight P b p₂ wt₂) {k : ℤ}
    (hk : P.toLinearMap (P.root s) wt₁ = (k : R)) :
    (wt₂ = wt₁ ∨ wt₂ = wt₁ + P.coroot s) ∧
      k ≤
        (if sphLength P b v < sphLength P b (v * RootPairing.weylGroup.ofIdx P s)
          then (1 : ℤ) else 0) -
        (@ite ℤ (wt₂ = wt₁ + P.coroot s)
          (Classical.propDecidable (wt₂ = wt₁ + P.coroot s)) 1 0) := by sorry

theorem lower_corner_length_positive_and_extLength {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {lam' : N} (hlam' : IsCoweight P lam')
    {x' : ExtAffineWeyl P} (hx' : IsOppGate P b lam' x') (u : P.weylGroup) :
    ∃ xu : ExtAffineWeyl P,
      IsLowerCornerElem P b lam' u xu ∧
      xu.dir = u ∧
      (∀ y : ExtAffineWeyl P, IsLowerCornerElem P b lam' u y → y = xu) ∧
      (∀ c : N, IsLowerCorner P b lam' u c ↔ c = xu.trans) ∧
      IsLengthPositive P b xu 1 ∧
      (∀ path : List P.weylGroup, IsShortestQBGPath P b u x'.dir path →
        extLength P b xu + (path.length - 1) = extLength P b x') := by sorry

theorem conjecture_4_46_part1 {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {lam' : N} (hlam' : IsCoweight P lam')
    {x' : ExtAffineWeyl P} (hx' : IsOppGate P b lam' x') (u : P.weylGroup)
    {path : List P.weylGroup} (hpath : IsShortestQBGPath P b u x'.dir path) :
    path.IsChain (fun v₁ v₂ =>
      ∀ y₁ y₂ : ExtAffineWeyl P,
        IsLowerCornerElem P b lam' v₁ y₁ → IsLowerCornerElem P b lam' v₂ y₂ →
          ExtBruhatCovers P b y₁ y₂) := by sorry

theorem lower_corners_pairwise_distinct_iff {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {lam' : N} (hlam' : IsCoweight P lam')
    {x' : ExtAffineWeyl P} (hx' : IsOppGate P b lam' x') :
    ((∀ (u₁ u₂ : P.weylGroup) (c : N),
        IsLowerCorner P b lam' u₁ c → IsLowerCorner P b lam' u₂ c → u₁ = u₂) ↔
      IsShrunkenRegular P b lam') ∧
    (IsShrunkenRegular P b lam' ↔
      ∀ s ∈ b.support, ∀ k : ℤ,
        P.toLinearMap (P.root s) (coweightAct P x'.dir⁻¹ lam') = (k : R) →
          (if sphLength P b x'.dir <
              sphLength P b (x'.dir * RootPairing.weylGroup.ofIdx P s)
            then (2 : ℤ) else 1) ≤ k) := by sorry

theorem lower_corner_iwahori_monotone {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {lam' : N} (hlam' : IsCoweight P lam')
    {x' : ExtAffineWeyl P} (hx' : IsOppGate P b lam' x') (u : P.weylGroup)
    {path : List P.weylGroup} (hpath : IsShortestQBGPath P b u x'.dir path) :
    path.IsChain (fun v₁ v₂ =>
      ∀ c₁ c₂ : N, IsLowerCorner P b lam' v₁ c₁ → IsLowerCorner P b lam' v₂ c₂ →
        IwahoriLe P b c₁ c₂) := by sorry

theorem lower_corner_iwahori_covers_of_shrunkenRegular {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {lam' : N} (hlam' : IsCoweight P lam')
    (hreg : IsShrunkenRegular P b lam') {x' : ExtAffineWeyl P} (hx' : IsOppGate P b lam' x') :
    (∀ (u : P.weylGroup) (xu : ExtAffineWeyl P),
      IsLowerCornerElem P b lam' u xu → IsOppGate P b xu.trans xu) ∧
    (∀ (u : P.weylGroup) (path : List P.weylGroup),
      IsShortestQBGPath P b u x'.dir path →
      path.IsChain (fun v₁ v₂ =>
        ∀ c₁ c₂ : N, IsLowerCorner P b lam' v₁ c₁ → IsLowerCorner P b lam' v₂ c₂ →
          IwahoriCovers P b c₁ c₂)) := by sorry

theorem lower_corner_rank_ge_two_coroot_counterexample {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (hcard : 2 ≤ b.support.card) :
    ∃ (lam' : N) (x' : ExtAffineWeyl P) (u : P.weylGroup) (path : List P.weylGroup)
      (v₁ v₂ : P.weylGroup) (c₁ c₂ mu : N),
      IsCorootLattice P lam' ∧ IsCoweight P lam' ∧ IsOppGate P b lam' x' ∧
      IsShortestQBGPath P b u x'.dir path ∧
      (∃ l₁ l₂ : List P.weylGroup, path = l₁ ++ v₁ :: v₂ :: l₂) ∧
      IsLowerCorner P b lam' v₁ c₁ ∧ IsLowerCorner P b lam' v₂ c₂ ∧
      IsCorootLattice P mu ∧
      IwahoriCovers P b c₁ mu ∧ IwahoriCovers P b mu c₂ ∧
      c₁ ≠ c₂ ∧ ¬ IwahoriCovers P b c₁ c₂ := by sorry

theorem conjecture_4_46_part2_iff_rank_one {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) :
    Conjecture446Part2 P b ↔ b.support.card = 1 := by sorry

theorem lower_corner_regular_coroot_counterexample {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) {s t : ι} (hs : s ∈ b.support) (ht : t ∈ b.support)
    (hst : s ≠ t) (hsupp : ∀ j : ι, j ∈ b.support ↔ j = s ∨ j = t)
    (hpst : P.pairingIn ℤ s t = -1) (hpts : P.pairingIn ℤ t s = -1) :
    ∃ (x' : ExtAffineWeyl P) (u : P.weylGroup) (path : List P.weylGroup) (v : P.weylGroup),
      IsCorootLattice P (P.coroot s) ∧ IsCoweight P (P.coroot s) ∧
      (∀ i : ι, b.IsPos i → P.toLinearMap (P.root i) (P.coroot s) ≠ 0) ∧
      IsOppGate P b (P.coroot s) x' ∧
      IsShortestQBGPath P b u x'.dir path ∧
      path = [u, v, x'.dir] ∧
      IsLowerCorner P b (P.coroot s) u 0 ∧
      IsLowerCorner P b (P.coroot s) v (P.coroot s) ∧
      IwahoriCovers P b 0 (P.coroot s + P.coroot t) ∧
      IwahoriCovers P b (P.coroot s + P.coroot t) (P.coroot s) ∧
      (0 : N) ≠ P.coroot s ∧ ¬ IwahoriCovers P b 0 (P.coroot s) := by sorry

theorem upper_corner_rank_ge_two_coroot_counterexample {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (hcard : 2 ≤ b.support.card) :
    ∃ (lam : N) (u v u' : P.weylGroup) (y₀ y₁ y₂ : ExtAffineWeyl P) (c₀ c₁ c₂ : N),
      IsCorootLattice P lam ∧ IsCoweight P lam ∧ IsGateChamber P b lam u ∧
      IsShortestQBGPath P b u u' [u, v, u'] ∧
      IsUpperCornerElem P b lam u y₀ ∧ IsUpperCornerElem P b lam v y₁ ∧
      IsUpperCornerElem P b lam u' y₂ ∧
      IsUpperCorner P b lam u c₀ ∧ IsUpperCorner P b lam v c₁ ∧
      IsUpperCorner P b lam u' c₂ ∧
      extLength P b y₀ + 3 ≤ extLength P b y₁ ∧ ¬ ExtBruhatCovers P b y₀ y₁ ∧
      ExtBruhatCovers P b y₂ y₁ ∧ ¬ ExtBruhatLe P b y₁ y₂ ∧
      IwahoriCovers P b c₂ c₁ ∧ ¬ IwahoriLe P b c₁ c₂ ∧ c₁ ≠ c₂ := by sorry

theorem conjecture_4_69_part1_iff_rank_one {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) :
    Conjecture469Part1 P b ↔ b.support.card = 1 := by sorry

theorem conjecture_4_69_part2_iff_rank_one {ι R M N : Type*} [Fintype ι] [Nonempty ι]
    [Field R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) :
    Conjecture469Part2 P b ↔ b.support.card = 1 := by sorry

end Arxiv261119137

end
