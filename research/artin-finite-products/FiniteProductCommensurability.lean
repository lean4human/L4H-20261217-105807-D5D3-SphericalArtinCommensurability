import Target

open Subgroup
open scoped Pointwise

namespace ArtinProductReduction

/-- A family of finite-index subgroups gives a finite-index subgroup of the finite product,
using left cosets without assuming that any subgroup is normal. -/
private theorem finiteIndex_pi {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] (H : ∀ i, Subgroup (G i))
    (finiteIndex : ∀ i, (H i).FiniteIndex) : (Subgroup.pi Set.univ H).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  let instanceFor (i : ι) : (H i).FiniteIndex := finiteIndex i
  have productFinite : Finite (∀ i, G i ⧸ H i) := inferInstance
  let cosetEquiv : ((∀ i, G i) ⧸ Subgroup.pi Set.univ H) ≃ (∀ i, G i ⧸ H i) :=
    (Quotient.congrRight (fun x y => by rw [QuotientGroup.leftRel_pi])).trans
      (Setoid.piQuotientEquiv _).symm
  exact Finite.of_equiv _ cosetEquiv.symm

/-- Restriction to the product subgroup identifies it with the product of the factors. -/
private def productSubgroupEquiv {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (H : ∀ i, Subgroup (G i)) : Subgroup.pi Set.univ H ≃* ∀ i, H i where
  toFun x i := ⟨x.val i, (Subgroup.mem_pi _).mp x.property i trivial⟩
  invFun x := ⟨fun i => (x i : G i), fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The exact finite-index isomorphism relation from the frozen target is preserved by finite
products. The factor types can vary with the index, and the empty product is included. -/
theorem finite_product_commensurable {ι : Type*} [Finite ι]
    {G H : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (H i)]
    (matched : ∀ i, ∃ (A : Subgroup (G i)) (B : Subgroup (H i)),
      A.FiniteIndex ∧ B.FiniteIndex ∧ Nonempty (A ≃* B)) :
    ∃ (A : Subgroup (∀ i, G i)) (B : Subgroup (∀ i, H i)),
      A.FiniteIndex ∧ B.FiniteIndex ∧ Nonempty (A ≃* B) := by
  classical
  choose A B indexA indexB equiv using matched
  refine ⟨Subgroup.pi Set.univ A, Subgroup.pi Set.univ B,
    finiteIndex_pi A indexA, finiteIndex_pi B indexB, ?_⟩
  exact ⟨(productSubgroupEquiv A).trans
    ((MulEquiv.piCongrRight fun i => (equiv i).some).trans (productSubgroupEquiv B).symm)⟩

end ArtinProductReduction

#print axioms ArtinProductReduction.finite_product_commensurable
