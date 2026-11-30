import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Sharp bound on (m[Q^k-Q^{k+1}]) for completely positive maps

Source: https://mathoverflow.net/questions/483846
Credit: @sserene7

The bound is uniform over the maps in the question for each matrix dimension
and each positive integer (k). We use the Frobenius inner product on real
matrices. For a self-adjoint map, quadratic forms between zero and the identity
express the spectral interval ([0,1]). Complete positivity is expressed by
a finite real Kraus representation. Largest eigenvalues are expressed as the
maxima of unit Rayleigh quotients. We restrict to a positive denominator,
where the source's ratio is defined.
-/

namespace OMA.S_mo_483846

open scoped BigOperators Matrix
open Matrix

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Frobenius pairing on real square matrices. -/
def frob {d : ℕ} (X Y : Mat d) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

/-- The quadratic form of a real square matrix. -/
def quad {d : ℕ} (X : Mat d) (v : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * X i j * v j

def Admissible {d : ℕ} (Q : Mat d →ₗ[ℝ] Mat d) : Prop :=
  (∀ X Y, frob (Q X) Y = frob X (Q Y)) ∧
  (∀ X, 0 ≤ frob (Q X) X ∧ frob (Q X) X ≤ frob X X) ∧
  (∃ (ι : Type) (_ : Fintype ι) (K : ι → Mat d), ∀ X, Q X = ∑ i, K i * X * (K i).transpose) ∧
  (∀ v, 0 ≤ quad (1 - Q 1) v)

def LargestMapEigenvalue {d : ℕ} (H : Mat d →ₗ[ℝ] Mat d) (r : ℝ) : Prop :=
  IsGreatest {z : ℝ | ∃ X : Mat d, frob X X = 1 ∧ z = frob (H X) X} r

def LargestMatrixEigenvalue {d : ℕ} (X : Mat d) (r : ℝ) : Prop :=
  IsGreatest {z : ℝ | ∃ v : Fin d → ℝ, (∑ i, v i ^ 2) = 1 ∧ z = quad X v} r

def values (d k : ℕ) : Set ℝ :=
  {z | ∃ Q : Mat d →ₗ[ℝ] Mat d, Admissible Q ∧
    ∃ a b : ℝ, 0 < b ∧ LargestMapEigenvalue (Q ^ k - Q ^ (k + 1)) b ∧
      LargestMatrixEigenvalue ((Q ^ k - Q ^ (k + 1)) 1) a ∧ z = a / b}

theorem main : ∀ d k : ℕ, 0 < d → 0 < k →
    IsGreatest (values d k) ((1 + Real.sqrt (d : ℝ)) / 2) := by
  sorry

end OMA.S_mo_483846
