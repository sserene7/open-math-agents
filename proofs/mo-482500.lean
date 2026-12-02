import OMAStatements.S_mo_482500
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
The last-coordinate axes and first-coordinate kernels of the fiber rings
form two mutual annihilator ideals in the product ring. The quotient by
the first ideal is cyclic and reflexive. Its dual is the second ideal.
Projection to the vector coordinate in each fiber is surjective, with
dimension growing arbitrarily large, so that ideal is not finite.
-/

open scoped BigOperators

namespace MO482500

structure Fiber (n : ℕ) where
  fst : ZMod 2
  vec : Fin n → ZMod 2
  last : ZMod 2

namespace Fiber

variable {n : ℕ}

theorem eq_of_coords {x y : Fiber n} (ha : x.fst = y.fst)
    (hv : x.vec = y.vec) (hb : x.last = y.last) : x = y := by
  cases x
  cases y
  cases ha
  cases hv
  cases hb
  rfl

def dot (v w : Fin n → ZMod 2) : ZMod 2 := ∑ i, v i * w i

theorem dot_comm (v w : Fin n → ZMod 2) : dot v w = dot w v := by
  simp only [dot, mul_comm]

@[simp] theorem dot_zero_left (v : Fin n → ZMod 2) : dot 0 v = 0 := by
  simp [dot]

@[simp] theorem dot_zero_right (v : Fin n → ZMod 2) : dot v 0 = 0 := by
  simp [dot]

theorem dot_add_left (v w u : Fin n → ZMod 2) : dot (v+w) u = dot v u + dot w u := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (v w u : Fin n → ZMod 2) : dot v (w+u) = dot v w + dot v u := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left (a : ZMod 2) (v w : Fin n → ZMod 2) :
    dot (a • v) w = a * dot v w := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_smul_right (a : ZMod 2) (v w : Fin n → ZMod 2) :
    dot v (a • w) = a * dot v w := by
  rw [dot_comm v, dot_smul_left, dot_comm w]

instance : Zero (Fiber n) := ⟨⟨0, 0, 0⟩⟩
instance : One (Fiber n) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Fiber n) := ⟨fun x y => ⟨x.fst+y.fst, x.vec+y.vec, x.last+y.last⟩⟩
instance : Neg (Fiber n) := ⟨fun x => ⟨-x.fst, -x.vec, -x.last⟩⟩
instance : Mul (Fiber n) := ⟨fun x y =>
  ⟨x.fst*y.fst, x.fst • y.vec + y.fst • x.vec,
    x.fst*y.last + y.fst*x.last + dot x.vec y.vec⟩⟩

@[simp] theorem fst_zero : (0 : Fiber n).fst = 0 := rfl
@[simp] theorem vec_zero : (0 : Fiber n).vec = 0 := rfl
@[simp] theorem last_zero : (0 : Fiber n).last = 0 := rfl
@[simp] theorem fst_one : (1 : Fiber n).fst = 1 := rfl
@[simp] theorem vec_one : (1 : Fiber n).vec = 0 := rfl
@[simp] theorem last_one : (1 : Fiber n).last = 0 := rfl
@[simp] theorem fst_add (x y : Fiber n) : (x+y).fst = x.fst+y.fst := rfl
@[simp] theorem vec_add (x y : Fiber n) : (x+y).vec = x.vec+y.vec := rfl
@[simp] theorem last_add (x y : Fiber n) : (x+y).last = x.last+y.last := rfl
@[simp] theorem fst_neg (x : Fiber n) : (-x).fst = -x.fst := rfl
@[simp] theorem vec_neg (x : Fiber n) : (-x).vec = -x.vec := rfl
@[simp] theorem last_neg (x : Fiber n) : (-x).last = -x.last := rfl
@[simp] theorem fst_mul (x y : Fiber n) : (x*y).fst = x.fst*y.fst := rfl
@[simp] theorem vec_mul (x y : Fiber n) : (x*y).vec = x.fst • y.vec + y.fst • x.vec := rfl
@[simp] theorem last_mul (x y : Fiber n) :
    (x*y).last = x.fst*y.last + y.fst*x.last + dot x.vec y.vec := rfl

instance : CommRing (Fiber n) where
  add_assoc := fun x y z => by apply Fiber.eq_of_coords <;> simp [add_assoc]
  add_comm := fun x y => by apply Fiber.eq_of_coords <;> simp [add_comm]
  zero_add := fun x => by apply Fiber.eq_of_coords <;> simp
  add_zero := fun x => by apply Fiber.eq_of_coords <;> simp
  neg_add_cancel := fun x => by
    apply Fiber.eq_of_coords
    · simp only [fst_add, fst_neg, fst_zero, neg_add_cancel]
    · simp only [vec_add, vec_neg, vec_zero, neg_add_cancel]
    · simp only [last_add, last_neg, last_zero, neg_add_cancel]
  zero_mul := fun x => by apply Fiber.eq_of_coords <;> simp
  mul_zero := fun x => by apply Fiber.eq_of_coords <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := fun x y z => by
    apply Fiber.eq_of_coords
    · simp [mul_assoc]
    · ext i
      simp
      ring
    · simp only [last_mul, fst_mul, vec_mul, dot_add_left, dot_add_right,
        dot_smul_left, dot_smul_right]
      ring
  mul_comm := fun x y => by
    apply Fiber.eq_of_coords
    · simp [mul_comm]
    · simp [add_comm]
    · simp only [last_mul]
      rw [dot_comm x.vec y.vec, add_comm (x.fst * y.last)]
  one_mul := fun x => by apply Fiber.eq_of_coords <;> simp
  mul_one := fun x => by apply Fiber.eq_of_coords <;> simp
  left_distrib := fun x y z => by
    apply Fiber.eq_of_coords
    · simp [mul_add]
    · ext i
      simp
      ring
    · simp only [last_mul, last_add, fst_add, vec_add, dot_add_right]
      ring
  right_distrib := fun x y z => by
    apply Fiber.eq_of_coords
    · simp [add_mul]
    · ext i
      simp
      ring
    · simp only [last_mul, last_add, fst_add, vec_add, dot_add_left]
      ring

instance : Nontrivial (Fiber n) := ⟨0, 1, fun h => zero_ne_one (congrArg Fiber.fst h)⟩

/-- The pure vector with prescribed coordinates. -/
def eps (v : Fin n → ZMod 2) : Fiber n := ⟨0, v, 0⟩

/-- The pure vector given by one standard basis element. -/
def basisVec (i : Fin n) : Fiber n := eps (fun j => if j = i then 1 else 0)

/-- A pure element of the last coordinate. -/
def soc (b : ZMod 2) : Fiber n := ⟨0, 0, b⟩

@[simp] theorem fst_eps (v : Fin n → ZMod 2) : (eps v).fst = 0 := rfl
@[simp] theorem vec_eps (v : Fin n → ZMod 2) : (eps v).vec = v := rfl
@[simp] theorem last_eps (v : Fin n → ZMod 2) : (eps v).last = 0 := rfl
@[simp] theorem fst_soc (b : ZMod 2) : (soc (n := n) b).fst = 0 := rfl
@[simp] theorem vec_soc (b : ZMod 2) : (soc (n := n) b).vec = 0 := rfl
@[simp] theorem last_soc (b : ZMod 2) : (soc (n := n) b).last = b := rfl

@[simp] theorem eps_mul_eps (v w : Fin n → ZMod 2) :
    eps v * eps w = soc (dot v w) := by
  apply Fiber.eq_of_coords <;> simp

@[simp] theorem mul_soc (x : Fiber n) (b : ZMod 2) : x * soc b = soc (x.fst*b) := by
  apply Fiber.eq_of_coords <;> simp

@[simp] theorem soc_zero : soc (n := n) 0 = 0 := rfl

theorem soc_one_ne_zero : soc (n := n) 1 ≠ 0 :=
  fun h => one_ne_zero (congrArg Fiber.last h)

theorem dot_basisVec (v : Fin n → ZMod 2) (i : Fin n) :
    dot v (basisVec i).vec = v i := by
  classical
  simp [dot, basisVec, mul_ite]

@[simp] theorem basisVec_mul_basisVec (i j : Fin n) :
    basisVec i * basisVec j = soc (if i = j then 1 else 0) := by
  change eps (basisVec i).vec * eps (basisVec j).vec = _
  rw [eps_mul_eps, dot_basisVec]
  simp [basisVec, eq_comm]

end Fiber
end MO482500

namespace MO482500.Frobenius

open scoped BigOperators

private def scal {n : ℕ} (u : ZMod 2) : Fiber n := ⟨u, 0, 0⟩
private abbrev zed (n : ℕ) : Fiber n := Fiber.soc 1
private abbrev unitVec {n : ℕ} (i : Fin n) : Fiber n := Fiber.basisVec i

private def fstAdd (n : ℕ) : Fiber n →+ ZMod 2 where
  toFun := Fiber.fst
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private def vecAdd {n : ℕ} (i : Fin n) : Fiber n →+ ZMod 2 where
  toFun := fun x => x.vec i
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private def lastAdd (n : ℕ) : Fiber n →+ ZMod 2 where
  toFun := Fiber.last
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private theorem scal_mul_coordinates {n : ℕ} (a : ZMod 2) (x : Fiber n) :
    scal a * x = ⟨a * x.fst, fun i => a * x.vec i, a * x.last⟩ := by
  apply Fiber.eq_of_coords
  · rfl
  · funext i
    simp [scal]
  · simp [scal]

private theorem last_mul_zed {n : ℕ} (r : Fiber n) : (r * zed n).last = r.fst := by
  simp [zed]

private theorem last_mul_unitVec {n : ℕ} (r : Fiber n) (i : Fin n) :
    (r * unitVec i).last = r.vec i := by
  rw [Fiber.last_mul, Fiber.dot_basisVec]
  simp [Fiber.basisVec]

theorem ann_firstZero {n : ℕ} (r : Fiber n) :
    (∀ x : Fiber n, x.fst = 0 → r * x = 0) ↔ r.fst = 0 ∧ r.vec = 0 := by
  constructor
  · intro h
    have hz := congrArg Fiber.last (h (zed n) rfl)
    have hs : r.fst = 0 := by rw [last_mul_zed] at hz; exact hz
    refine ⟨hs, ?_⟩
    funext i
    have he := congrArg Fiber.last (h (unitVec i) rfl)
    rw [last_mul_unitVec] at he
    exact he
  · rintro ⟨hf,hv⟩ x hx
    apply Fiber.eq_of_coords <;> simp [hf, hv, hx]

theorem vec_surjective (n : ℕ) : Function.Surjective (Fiber.vec (n := n)) :=
  fun v => ⟨⟨0,v,0⟩,rfl⟩

theorem all_vec_surjective (d : ℕ → ℕ) :
    Function.Surjective (fun x : ∀ n, Fiber (d n) => fun n => (x n).vec) := by
  intro v
  exact ⟨fun n => ⟨0,v n,0⟩,rfl⟩

theorem exists_multiplier {n : ℕ} (J : Ideal (Fiber n))
    (hJ : ∀ x : Fiber n, x ∈ J ↔ x.fst = 0) (f : J →ₗ[Fiber n] Fiber n) :
    ∃ r : Fiber n, ∀ x : J, f x = r * (x : Fiber n) := by
  classical
  let Z : J := ⟨zed n,(hJ _).2 rfl⟩
  let E (i : Fin n) : J := ⟨unitVec i,(hJ _).2 rfl⟩
  let c := (f Z).last
  let a := fun i => (f (E i)).last
  refine ⟨⟨c,a,0⟩, ?_⟩
  intro x
  have hx0 := (hJ x).mp x.property
  have hz_x : zed n • x = 0 := by
    apply Subtype.ext
    change zed n * (x : Fiber n) = 0
    apply Fiber.eq_of_coords <;> simp [zed, hx0]
  have hfst : (f x).fst = 0 := by
    have h := f.map_smul (zed n) x
    rw [hz_x,map_zero] at h
    have hh := congrArg Fiber.last h
    have he : zed n • f x = f x * zed n := by rw [smul_eq_mul,mul_comm]
    rw [he,last_mul_zed] at hh
    exact hh.symm
  have hvec (i : Fin n) : (f x).vec i = c * (x : Fiber n).vec i := by
    have hx_i : unitVec i • x = (scal (n := n) ((x : Fiber n).vec i)) • Z := by
      apply Subtype.ext
      change unitVec i * (x : Fiber n) = scal ((x : Fiber n).vec i) * zed n
      apply Fiber.eq_of_coords
      · simp [unitVec, scal, Fiber.basisVec]
      · simp [unitVec, scal, Fiber.basisVec, hx0]
      · simp [unitVec, scal, hx0, Fiber.basisVec, Fiber.dot, ite_mul]
    have h := f.map_smul (unitVec i) x
    rw [hx_i, f.map_smul] at h
    have hh := congrArg Fiber.last h
    change (scal ((x : Fiber n).vec i) * f Z).last = (unitVec i * f x).last at hh
    rw [mul_comm (unitVec i),last_mul_unitVec,scal_mul_coordinates] at hh
    simpa [c,mul_comm] using hh.symm
  have hdecomp :
      (∑ i : Fin n, scal (n := n) ((x : Fiber n).vec i) • E i) +
        scal (n := n) ((x : Fiber n).last) • Z = x := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
    apply Fiber.eq_of_coords
    · change fstAdd n (_ + _) = _
      simp [map_add,map_sum,fstAdd,E,Z,scal_mul_coordinates,unitVec,zed,Fiber.basisVec,hx0]
    · funext i
      change vecAdd i (_ + _) = _
      simp [map_add,map_sum,vecAdd,E,Z,scal_mul_coordinates,unitVec,zed,Fiber.basisVec,mul_ite]
    · change lastAdd n (_ + _) = _
      simp [map_add,map_sum,lastAdd,E,Z,unitVec,zed,Fiber.basisVec,scal]
  have hlast : (f x).last = (∑ i : Fin n, a i * (x : Fiber n).vec i) + c * (x : Fiber n).last := by
    have he := congrArg (lastAdd n) (congrArg f hdecomp)
    simp only [map_add,map_sum,map_smul,smul_eq_mul,scal_mul_coordinates] at he
    simpa [lastAdd,a,c,mul_comm] using he.symm
  apply Fiber.eq_of_coords
  · simp [Fiber.fst_mul,hfst,hx0]
  · funext i
    simp [Fiber.vec_mul,hx0,hvec]
  · simp [Fiber.last_mul,hx0,hlast,Fiber.dot,add_comm]


end MO482500.Frobenius

namespace MO482500

section Cyclic

variable {R : Type*} [CommRing R]

abbrev CyclicQuotient (I : Ideal R) := R ⧸ (I : Submodule R R)

private theorem mkQ_eq_smul_one (I : Ideal R) (r : R) :
    (I : Submodule R R).mkQ r = r • (I : Submodule R R).mkQ 1 := by
  simpa using ((I : Submodule R R).mkQ).map_smul r (1 : R)

private def evalOne (I J : Ideal R) (hJ : ∀ r, r ∈ J ↔ ∀ a ∈ I, a * r = 0) :
    Module.Dual R (CyclicQuotient I) →ₗ[R] J where
  toFun f := ⟨f ((I : Submodule R R).mkQ 1), (hJ _).mpr fun a ha => by
    have hz : (I : Submodule R R).mkQ a = 0 :=
      (Submodule.Quotient.mk_eq_zero (I : Submodule R R)).mpr ha
    have hh := congrArg f hz
    rw [mkQ_eq_smul_one, map_smul, map_zero] at hh
    exact hh⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem evalOne_bijective (I J : Ideal R) (hJ : ∀ r, r ∈ J ↔ ∀ a ∈ I, a * r = 0) :
    Function.Bijective (evalOne I J hJ) := by
  constructor
  · intro f g he
    have hOne : f ((I : Submodule R R).mkQ 1) = g ((I : Submodule R R).mkQ 1) :=
      congrArg Subtype.val he
    apply LinearMap.ext
    intro q
    obtain ⟨r, rfl⟩ := (I : Submodule R R).mkQ_surjective q
    rw [mkQ_eq_smul_one, map_smul, map_smul, hOne]
  · intro b
    let mulBy : R →ₗ[R] R :=
      { toFun := fun r => r * (b : R)
        map_add' := fun r s => add_mul r s _
        map_smul' := fun a r => mul_assoc a r _ }
    have hKer : (I : Submodule R R) ≤ LinearMap.ker mulBy := by
      intro a ha
      exact LinearMap.mem_ker.mpr ((hJ _).mp b.property a ha)
    refine ⟨(I : Submodule R R).liftQ mulBy hKer, Subtype.ext ?_⟩
    change ((I : Submodule R R).liftQ mulBy hKer) ((I : Submodule R R).mkQ 1) = (b : R)
    rw [← LinearMap.comp_apply, (I : Submodule R R).liftQ_mkQ]
    change (1 : R) * (b : R) = (b : R)
    exact one_mul _

noncomputable def dualCyclicEquiv (I J : Ideal R) (hJ : ∀ r, r ∈ J ↔ ∀ a ∈ I, a * r = 0) :
    Module.Dual R (CyclicQuotient I) ≃ₗ[R] J :=
  LinearEquiv.ofBijective (evalOne I J hJ) (evalOne_bijective I J hJ)

theorem cyclic_is_finite (I : Ideal R) : Module.Finite R (CyclicQuotient I) :=
  Module.Finite.of_surjective (I : Submodule R R).mkQ (I : Submodule R R).mkQ_surjective

theorem cyclic_is_reflexive (I J : Ideal R)
    (hJ : ∀ r, r ∈ J ↔ ∀ a ∈ I, a * r = 0)
    (hI : ∀ r, r ∈ I ↔ ∀ b ∈ J, r * b = 0)
    (hExtend : ∀ g : J →ₗ[R] R, ∃ r : R, ∀ b : J, g b = r * (b : R)) :
    Function.Bijective (Module.Dual.eval R (CyclicQuotient I)) := by
  let e := dualCyclicEquiv I J hJ
  have hEval (r : R) (f : Module.Dual R (CyclicQuotient I)) :
      Module.Dual.eval R (CyclicQuotient I) ((I : Submodule R R).mkQ r) f =
        r * (e f : R) := by
    rw [Module.Dual.eval_apply, mkQ_eq_smul_one, map_smul]
    rfl
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := (I : Submodule R R).mkQ_surjective x
    obtain ⟨s, rfl⟩ := (I : Submodule R R).mkQ_surjective y
    have hMem : r - s ∈ I := (hI _).mpr fun b hb => by
      let v : J := ⟨b, hb⟩
      have h := LinearMap.congr_fun hxy (e.symm v)
      rw [hEval, hEval, e.apply_symm_apply] at h
      simpa only [sub_mul, sub_eq_zero] using h
    have hz : (I : Submodule R R).mkQ (r - s) = 0 :=
      (Submodule.Quotient.mk_eq_zero (I : Submodule R R)).mpr hMem
    rwa [map_sub, sub_eq_zero] at hz
  · intro H
    obtain ⟨r, hr⟩ := hExtend (H.comp e.symm.toLinearMap)
    refine ⟨(I : Submodule R R).mkQ r, ?_⟩
    ext f
    rw [hEval]
    simpa using (hr (e f)).symm

end Cyclic

section Product

variable {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)]

private noncomputable def singleIdeal (I : ∀ i, Ideal (R i)) (i : ι) (x : I i) :
    Ideal.pi I := by
  classical
  refine ⟨Pi.single i (x : R i), (Ideal.mem_pi _ _).mpr ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    simp [x.property]
  · rw [Pi.single_eq_of_ne h]
    exact (I j).zero_mem

theorem product_annihilation (I J : ∀ i, Ideal (R i))
    (h : ∀ i r, r ∈ J i ↔ ∀ a ∈ I i, a * r = 0) :
    ∀ r, r ∈ Ideal.pi J ↔ ∀ a ∈ Ideal.pi I, a * r = 0 := by
  classical
  intro r
  constructor
  · intro hr a ha
    funext i
    exact (h i _).mp ((Ideal.mem_pi _ _).mp hr i) (a i) ((Ideal.mem_pi _ _).mp ha i)
  · intro hr
    apply (Ideal.mem_pi _ _).mpr
    intro i
    apply (h i _).mpr
    intro a ha
    let x := singleIdeal R I i ⟨a, ha⟩
    have hh := congrFun (hr (x : ∀ i, R i) x.property) i
    simpa [x, singleIdeal, Pi.mul_apply] using hh

private noncomputable def restrictFiber (I : ∀ i, Ideal (R i))
    (f : Ideal.pi I →ₗ[∀ i, R i] (∀ i, R i)) (i : ι) : I i →ₗ[R i] R i where
  toFun x := f (singleIdeal R I i x) i
  map_add' x y := by
    classical
    have h : singleIdeal R I i (x + y) = singleIdeal R I i x + singleIdeal R I i y := by
      apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simp [singleIdeal]
      · simp [singleIdeal, Pi.single_eq_of_ne hj]
    rw [h, map_add]
    rfl
  map_smul' a x := by
    classical
    have h : singleIdeal R I i (a • x) = (Pi.single i a) • singleIdeal R I i x := by
      apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simp [singleIdeal, smul_eq_mul, Pi.mul_apply]
      · simp [singleIdeal, Pi.single_eq_of_ne hj, smul_eq_mul, Pi.mul_apply]
    rw [h, map_smul]
    simp [smul_eq_mul]

theorem extend_product_ideal (I : ∀ i, Ideal (R i))
    (h : ∀ i (f : I i →ₗ[R i] R i), ∃ r : R i, ∀ x : I i, f x = r * (x : R i))
    (f : Ideal.pi I →ₗ[∀ i, R i] (∀ i, R i)) :
    ∃ r : ∀ i, R i, ∀ x : Ideal.pi I, f x = r * (x : ∀ i, R i) := by
  classical
  choose r hr using fun i => h i (restrictFiber R I f i)
  refine ⟨r, fun x => funext fun i => ?_⟩
  let v : I i := ⟨(x : ∀ i, R i) i, (Ideal.mem_pi _ _).mp x.property i⟩
  have hSingle : singleIdeal R I i v = (Pi.single i (1 : R i)) • x := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp [singleIdeal, v, smul_eq_mul]
    · simp [singleIdeal, Pi.single_eq_of_ne hj, smul_eq_mul]
  have hEval : f (singleIdeal R I i v) i = f x i := by
    rw [hSingle, map_smul]
    simp [smul_eq_mul]
  exact hEval.symm.trans (hr i v)

end Product


end MO482500

open scoped BigOperators

namespace MO482500

/-- If an ideal has arbitrarily large vector images in the fibers, it cannot be finitely generated. -/
theorem not_fg_of_fiber_vectors (I : Ideal (∀ n : ℕ, Fiber n))
    (hzero : ∀ x ∈ I, ∀ n, (x n).fst = 0)
    (hsurj : ∀ n (v : Fin n → ZMod 2), ∃ x ∈ I, (x n).vec = v) :
    ¬ I.FG := by
  classical
  rintro ⟨s, hs⟩
  let n := s.card + 1
  let V := Fin n → ZMod 2
  let img : Finset V := s.image fun x => (x n).vec
  let spanV : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (img : Set V)
  have hspan (x : ∀ n : ℕ, Fiber n)
      (hx : x ∈ Submodule.span (∀ n : ℕ, Fiber n) (s : Set (∀ n : ℕ, Fiber n))) :
      (x n).vec ∈ spanV := by
    refine Submodule.span_induction (p := fun y _ => (y n).vec ∈ spanV) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
    · simp
    · intro y z _ _ hy hz
      rw [Pi.add_apply, Fiber.vec_add]
      exact spanV.add_mem hy hz
    · intro a y hy hyv
      have hyI : y ∈ I := hs ▸ hy
      change (((a n) * (y n)).vec) ∈ spanV
      rw [Fiber.vec_mul, hzero y hyI n, zero_smul, add_zero]
      exact spanV.smul_mem _ hyv
  have hall : spanV = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    obtain ⟨x, hx, he⟩ := hsurj n v
    rw [← he]
    apply hspan x
    change x ∈ Ideal.span (s : Set (∀ n : ℕ, Fiber n))
    rwa [hs]
  have hdim : n ≤ img.card := by
    have he := finrank_span_finset_le_card (R := ZMod 2) img
    change Module.finrank (ZMod 2) spanV ≤ img.card at he
    rw [hall, finrank_top, Module.finrank_pi_fintype] at he
    simpa [V] using he
  exact (Nat.not_succ_le_self s.card) (hdim.trans Finset.card_image_le)

theorem pi_not_fg_of_fiber_vectors (I : ∀ n : ℕ, Ideal (Fiber n))
    (hzero : ∀ n x, x ∈ I n → x.fst = 0)
    (heps : ∀ n (v : Fin n → ZMod 2), Fiber.eps v ∈ I n) :
    ¬ (Ideal.pi I).FG := by
  apply not_fg_of_fiber_vectors (Ideal.pi I)
  · intro x hx n
    exact hzero n (x n) ((Ideal.mem_pi I x).mp hx n)
  · intro n v
    refine ⟨Pi.single n (Fiber.eps v), ?_, ?_⟩
    · apply (Ideal.mem_pi I _).mpr
      intro k
      by_cases hk : k = n
      · subst k
        simpa using heps n v
      · rw [Pi.single_eq_of_ne hk]
        exact (I k).zero_mem
    · simp

end MO482500

namespace MO482500

private def scalarProjection (n : ℕ) : Fiber n →+* ZMod 2 where
  toFun := Fiber.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def headIdeal (n : ℕ) : Ideal (Fiber n) := RingHom.ker (scalarProjection n)

private theorem mem_headIdeal {n : ℕ} (r : Fiber n) : r ∈ headIdeal n ↔ r.fst = 0 := Iff.rfl

private def socleIdeal (n : ℕ) : Ideal (Fiber n) := Ideal.span {Fiber.soc 1}

private theorem mem_socleIdeal {n : ℕ} (r : Fiber n) :
    r ∈ socleIdeal n ↔ r.fst = 0 ∧ r.vec = 0 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    simp
  · rintro ⟨hf, hv⟩
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨⟨r.last, 0, 0⟩, ?_⟩
    rw [Fiber.mul_soc, mul_one]
    exact Fiber.eq_of_coords hf.symm hv.symm rfl

private theorem head_annihilates_socle (n : ℕ) (r : Fiber n) :
    r ∈ headIdeal n ↔ ∀ a ∈ socleIdeal n, a * r = 0 := by
  constructor
  · intro hr a ha
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hr' := (mem_headIdeal r).mp hr
    rw [mul_assoc, mul_comm (Fiber.soc 1) r, Fiber.mul_soc, hr', zero_mul, Fiber.soc_zero, mul_zero]
  · intro hr
    apply (mem_headIdeal r).mpr
    have h := hr (Fiber.soc 1) (Ideal.mem_span_singleton_self _)
    rw [mul_comm, Fiber.mul_soc, mul_one] at h
    exact congrArg Fiber.last h

private theorem socle_annihilates_head (n : ℕ) (r : Fiber n) :
    r ∈ socleIdeal n ↔ ∀ x ∈ headIdeal n, x * r = 0 := by
  rw [mem_socleIdeal, ← Frobenius.ann_firstZero]
  constructor
  · intro h x hx
    rw [mul_comm]
    exact h x ((mem_headIdeal x).mp hx)
  · intro h x hx
    rw [mul_comm]
    exact h x ((mem_headIdeal x).mpr hx)

theorem finite_reflexive_with_nonfinite_dual : ¬ (type_of% @OMA.S_mo_482500.main) := by
  intro h
  let R := ∀ n : ℕ, Fiber n
  let I := Ideal.pi socleIdeal
  let J := Ideal.pi headIdeal
  have hJ : ∀ r : R, r ∈ J ↔ ∀ a ∈ I, a * r = 0 :=
    product_annihilation Fiber socleIdeal headIdeal head_annihilates_socle
  have hI : ∀ r : R, r ∈ I ↔ ∀ b ∈ J, r * b = 0 := by
    intro r
    simpa only [mul_comm r] using
      product_annihilation Fiber headIdeal socleIdeal socle_annihilates_head r
  have hExtend : ∀ f : J →ₗ[R] R, ∃ r : R, ∀ x : J, f x = r * (x : R) :=
    extend_product_ideal Fiber headIdeal fun i =>
      Frobenius.exists_multiplier (headIdeal i) mem_headIdeal
  have hDual := h R (CyclicQuotient I) (cyclic_is_finite I)
    (cyclic_is_reflexive I J hJ hI hExtend)
  let e := dualCyclicEquiv I J hJ
  have := hDual
  have hFinite : Module.Finite R J := Module.Finite.of_surjective e.toLinearMap e.surjective
  have hFG : J.FG := (Submodule.fg_top (J : Submodule R R)).mp (Module.finite_def.mp hFinite)
  exact pi_not_fg_of_fiber_vectors headIdeal (fun _ r hr => (mem_headIdeal r).mp hr)
    (fun _ v => (mem_headIdeal _).mpr (Fiber.fst_eps v)) hFG

end MO482500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482500.main) :=
  MO482500.finite_reflexive_with_nonfinite_dual
