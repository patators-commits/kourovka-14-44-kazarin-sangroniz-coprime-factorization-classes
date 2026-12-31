module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Pointwise

namespace Kourovka.«14.44»

/-- **Exact Order Multiplicativity of Coprime Subgroup Factorizations:**
if `G = A B` (`(A : Set G) * (B : Set G) = Set.univ`) for subgroups `A, B` of coprime orders in a
finite group `G`, then `Nat.card G = Nat.card A * Nat.card B`. -/
theorem card_eq_mul_of_mul_univ_coprime
    (G : Type*) [Group G] [Finite G] (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card G = Nat.card A * Nat.card B := by
  sorry

/-- **P. X. Gallagher's Conjugacy-Class Theorem (`Math. Z. 1970`):**
for every finite group `G` and every normal subgroup `N : Subgroup G` (`[N.Normal]`),
`k(G) ≤ k(N) * k(G ⧸ N)`. -/
theorem gallagher_conjClasses_le_mul_quotient
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)) := by
  sorry

/-- **Unconditional Resolution of Kazarin–Sangroniz (`Kourovka 14.44`) for Normal Left Factor (`A ⊴ G`):**
if `G = A B` with `(|A|, |B|) = 1` and `A.Normal`, then `k(G) ≤ k(A) * k(B)`. -/
theorem kourovka_14_44.variants.normal_left
    (G : Type) [Group G] [Finite G] (A B : Subgroup G) [A.Normal]
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  sorry

/-- **Unconditional Resolution of Kazarin–Sangroniz (`Kourovka 14.44`) for Normal Right Factor (`B ⊴ G`):**
if `G = A B` with `(|A|, |B|) = 1` and `B.Normal`, then `k(G) ≤ k(A) * k(B)`. -/
theorem kourovka_14_44.variants.normal_right
    (G : Type) [Group G] [Finite G] (A B : Subgroup G) [B.Normal]
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  sorry

/-- **Exact Conjugacy-Class Multiplicativity for Elementwise-Commuting Coprime Factorizations:**
if `G = A B` with `(|A|, |B|) = 1` and every element of `A` commutes with every element of `B`,
then `k(G) = k(A) * k(B)`. -/
theorem kourovka_14_44.variants.commuting_factors_eq
    (G : Type) [Group G] [Finite G] (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B))
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card (ConjClasses G) =
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  sorry

/-- **Unconditional Resolution of Kazarin–Sangroniz (`Kourovka 14.44`) with Exact Equality `=`
for All Finite Nilpotent Groups:** -/
theorem kourovka_14_44.variants.nilpotent_eq
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) =
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  sorry

/-- **Necessity of Coprimality (`Kourovka Archive 11.43` Sharpness Theorem):**
without `(Nat.card A).Coprime (Nat.card B)`, there exists a finite group `G` and subgroups `A, B`
with `(A : Set G) * (B : Set G) = Set.univ` and `k(A) * k(B) < k(G)` (realized at `|G| = 60` by
`DihedralGroup 30` with dihedral subgroups of orders `6` and `10`, where `3 * 4 = 12 < 18`). -/
theorem exists_mul_univ_not_le_without_coprime :
    ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ A B : Subgroup G,
        (A : Set G) * (B : Set G) = Set.univ ∧
        Nat.card (ConjClasses A) * Nat.card (ConjClasses B) < Nat.card (ConjClasses G) := by
  sorry

end Kourovka.«14.44»
