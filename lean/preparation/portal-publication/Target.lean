import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PresentedGroup

def artinWord {n : ℕ} (M : CoxeterMatrix (Fin n)) (i j : Fin n) : FreeGroup (Fin n) :=
  ((CoxeterSystem.alternatingWord i j (M i j)).map FreeGroup.of).prod

abbrev artinGroup {n : ℕ} (M : CoxeterMatrix (Fin n)) :=
  PresentedGroup {r : FreeGroup (Fin n) | ∃ i j : Fin n, 2 ≤ M i j ∧
    r = artinWord M i j * (artinWord M j i)⁻¹}

def wordMetricFor (K : Type) [Group K] (d : K → K → ℕ) : Prop :=
  ∃ S : Set K, S.Finite ∧
    ∀ x y : K, ∀ n : ℕ, d x y ≤ n ↔
      ∃ w : List K, w.length ≤ n ∧ w.prod = x⁻¹ * y ∧
        ∀ z ∈ w, z ∈ S ∨ z⁻¹ ∈ S

def quasiIsometric (K L : Type) [Group K] [Group L] : Prop :=
  ∃ (d : K → K → ℕ) (e : L → L → ℕ),
    wordMetricFor K d ∧ wordMetricFor L e ∧
    ∃ (f : K → L) (A B : ℕ), 1 ≤ A ∧
      (∀ x y : K, e (f x) (f y) ≤ A * d x y + B ∧
        d x y ≤ A * e (f x) (f y) + B) ∧
      ∀ z : L, ∃ x : K, e (f x) z ≤ B

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (M : CoxeterMatrix (Fin n)) (N : CoxeterMatrix (Fin m)),
    Finite M.Group → Finite N.Group →
    quasiIsometric (artinGroup M) (artinGroup N) →
    ∃ (H : Subgroup (artinGroup M)) (K : Subgroup (artinGroup N)),
      H.FiniteIndex ∧ K.FiniteIndex ∧ Nonempty (H ≃* K)