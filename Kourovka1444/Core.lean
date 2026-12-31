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

section
variable {G : Type*} [Group G] {A B : Subgroup G}

private theorem cover (h : (A : Set G) * (B : Set G) = Set.univ) :
    Function.Surjective (fun p : A × B => (p.1 : G) * p.2) := by
  intro x
  obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.mp
    (show x ∈ (A : Set G) * (B : Set G) by rw [h]; trivial)
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩
end

/-- Exact order multiplicativity for coprime subgroup factorizations `G = A B`. -/
theorem card_eq_mul_of_mul_univ_coprime
    (G : Type*) [Group G] [Finite G] (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card G = Nat.card A * Nat.card B := by
  apply le_antisymm
  · simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective _ (cover hmul)
  · exact Nat.le_of_dvd Nat.card_pos
      (hcop.mul_dvd_of_dvd_of_dvd A.card_subgroup_dvd_card B.card_subgroup_dvd_card)

abbrev CP (X : Type*) [Group X] := {p : X × X // Commute p.1 p.2}

section
variable {G : Type*} [Group G]

private theorem class_iff {x y : G} :
    ConjClasses.mk x = ConjClasses.mk y ↔ ∃ g : G, g * x = y * g := by
  constructor
  · intro h
    have hc : IsConj x y := Quotient.exact h
    obtain ⟨g, hg⟩ := hc
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    apply Quotient.sound
    exact (show IsConj x y from
      ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩, hg⟩)

private theorem class_rep (c : ConjClasses G) :
    ∃ x : G, ConjClasses.mk x = c := by
  exact Quotient.exists_rep c

private theorem cp_card (X : Type*) [Group X] [Finite X] :
    Nat.card (CP X) = Nat.card X * Nat.card (ConjClasses X) := by
  classical
  let r : ConjClasses X → X := fun c => (class_rep c).choose
  have hr (c : ConjClasses X) : ConjClasses.mk (r c) = c :=
    (class_rep c).choose_spec
  have ht₀ (x : X) : ∃ g : X, g * r (ConjClasses.mk x) = x * g :=
    class_iff.mp (hr (ConjClasses.mk x))
  let t : X → X := fun x => (ht₀ x).choose
  have ht (x : X) : t x * r (ConjClasses.mk x) = x * t x :=
    (ht₀ x).choose_spec
  let f : CP X → X × ConjClasses X :=
    fun p => (p.1.2 * t p.1.1, ConjClasses.mk p.1.1)
  have htrans (x y : X) (h : Commute x y) :
      y * t x * r (ConjClasses.mk x) = x * (y * t x) := by
    rw [mul_assoc, ht, ← mul_assoc, ← h.eq, mul_assoc]
  have hi : Function.Injective f := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨⟨u, v⟩, k⟩ e
    have e₁ : y * t x = v * t u := congrArg Prod.fst e
    have e₂ : ConjClasses.mk x = ConjClasses.mk u := congrArg Prod.snd e
    have he := htrans x y h
    rw [e₁, e₂, htrans u v k] at he
    have hu : u = x := mul_right_cancel he
    subst u
    exact Subtype.ext (Prod.ext rfl (mul_right_cancel e₁))
  have hs : Function.Surjective f := by
    rintro ⟨g, c⟩
    let x := g * r c * g⁻¹
    have hx : g * r c = x * g := by simp [x, mul_assoc]
    have hc : ConjClasses.mk x = c :=
      (class_iff.mpr ⟨g, hx⟩).symm.trans (hr c)
    let y := g * (t x)⁻¹
    have hy : y * t x = g := by simp [y, mul_assoc]
    have hxy : Commute x y := by
      change x * y = y * x
      refine mul_right_cancel (show x * y * t x = y * x * t x from ?_)
      rw [mul_assoc, hy, ← hx, mul_assoc y, ← ht, hc, ← mul_assoc y, hy]
    exact ⟨⟨(x, y), hxy⟩, Prod.ext hy hc⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)

private theorem cp_bound [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card (CP G) ≤ Nat.card (CP (G ⧸ N)) * Nat.card (CP N) := by
  classical
  let π := QuotientGroup.mk' N
  have hex (x : G) (q : G ⧸ N) :
      ∃ z : G, ∀ y, π y = q → Commute x y → π z = q ∧ Commute x z := by
    by_cases h : ∃ y, π y = q ∧ Commute x y
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, fun _ _ _ => hz⟩
    · exact ⟨1, fun y a b => (h ⟨y, a, b⟩).elim⟩
  let s := fun x q => (hex x q).choose
  let d := fun x y => (s x (π y))⁻¹ * y
  have hd (x y : G) (h : Commute x y) : d x y ∈ N ∧ Commute x (d x y) := by
    have hs : π (s x (π y)) = π y ∧ Commute x (s x (π y)) :=
      (hex x (π y)).choose_spec y rfl h
    refine ⟨?_, hs.2.inv_right.mul_right h⟩
    have he : π (d x y) = 1 := by
      unfold d
      rw [map_mul, map_inv, hs.1, inv_mul_cancel]
    change d x y ∈ (QuotientGroup.mk' N).ker at he
    rwa [QuotientGroup.ker_mk'] at he
  have dec (x y z : G) (h : π y = π z) (e : d x y = d x z) : y = z := by
    unfold d at e
    rw [h] at e
    exact mul_left_cancel e
  let f : CP G → CP (G ⧸ N) × CP N := by
    rintro ⟨⟨x, y⟩, h⟩
    change Commute x y at h
    have a := hd x y h
    have b := hd (d x y) x a.2.symm
    refine ⟨⟨(π x, π y), ?_⟩, ⟨(⟨d x y, a.1⟩, ⟨d (d x y) x, b.1⟩), ?_⟩⟩
    · change π x * π y = π y * π x
      rw [← map_mul, ← map_mul, h.eq]
    · exact Subtype.ext b.2.eq
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨⟨x, y⟩, h⟩ ⟨⟨u, v⟩, k⟩ e
  have e₁ := congrArg Subtype.val (congrArg Prod.fst e)
  have e₂ := congrArg Subtype.val (congrArg Prod.snd e)
  have ed : d x y = d u v := congrArg Subtype.val (congrArg Prod.fst e₂)
  have ex : d (d x y) x = d (d u v) u := congrArg Subtype.val (congrArg Prod.snd e₂)
  rw [ed] at ex
  have hx := dec (d u v) x u (congrArg Prod.fst e₁) ex
  subst u
  exact Subtype.ext (Prod.ext rfl (dec x y v (congrArg Prod.snd e₁) ed))
end

/-- Gallagher's conjugacy-class inequality `k(G) ≤ k(N) * k(G ⧸ N)`. -/
theorem gallagher_conjClasses_le_mul_quotient
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card G from Nat.card_pos)
  calc
    _ = Nat.card (CP G) := (cp_card G).symm
    _ ≤ _ := cp_bound N
    _ = _ := by
      rw [cp_card, cp_card, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
      ring

private theorem class_transfer {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y]
    (f : X →* Y) (hf : Function.Surjective f) (hc : Nat.card X = Nat.card Y) :
    Nat.card (ConjClasses Y) = Nat.card (ConjClasses X) := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  let e := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card Y by
    simpa only [Nat.card_eq_fintype_card] using hc)
  have hi : Function.Injective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mpr (e.symm.surjective.comp hf)
  have hb : Function.Bijective f := ⟨fun _ _ h => hi (congrArg e.symm h), hf⟩
  let E := Equiv.ofBijective f hb
  have hp : Nat.card (CP X) = Nat.card (CP Y) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (E.prodCongr E) ?_
    intro p
    change p.1 * p.2 = p.2 * p.1 ↔ f p.1 * f p.2 = f p.2 * f p.1
    rw [← map_mul, ← map_mul, hb.1.eq_iff]
  rw [cp_card, cp_card, hc] at hp
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hp.symm

/-- Kourovka 14.44 for coprime factorizations with normal left factor. -/
theorem kourovka_14_44.variants.normal_left
    (G : Type) [Group G] [Finite G] (A B : Subgroup G) [A.Normal]
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  let π := QuotientGroup.mk' A
  have hs : Function.Surjective (π.comp B.subtype) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A q
    obtain ⟨⟨a, b⟩, rfl⟩ := cover hmul x
    refine ⟨b, ?_⟩
    change π b = π ((a : G) * b)
    have ha : π a = 1 := by
      change (a : G) ∈ (QuotientGroup.mk' A).ker
      rw [QuotientGroup.ker_mk']
      exact a.2
    rw [map_mul, ha, one_mul]
  have hc : Nat.card B = Nat.card (G ⧸ A) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card A from Nat.card_pos)
    rw [← card_eq_mul_of_mul_univ_coprime G A B hmul hcop, Nat.mul_comm,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup A]
  simpa only [class_transfer _ hs hc] using gallagher_conjClasses_le_mul_quotient G A

/-- Kourovka 14.44 for coprime factorizations with normal right factor. -/
theorem kourovka_14_44.variants.normal_right
    (G : Type) [Group G] [Finite G] (A B : Subgroup G) [B.Normal]
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) ≤
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  rw [Nat.mul_comm]
  refine kourovka_14_44.variants.normal_left G B A ?_ hcop.symm
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨⟨a, b⟩, h⟩ := cover hmul x⁻¹
  change (a : G) * b = x⁻¹ at h
  exact Set.mem_mul.mpr ⟨_, B.inv_mem b.2, _, A.inv_mem a.2,
    by rw [← mul_inv_rev, h, inv_inv]⟩

private theorem class_prod (X Y : Type) [Group X] [Group Y] [Finite X] [Finite Y] :
    Nat.card (ConjClasses (X × Y)) =
      Nat.card (ConjClasses X) * Nat.card (ConjClasses Y) := by
  let e : CP (X × Y) ≃ CP X × CP Y :=
    { toFun := fun z =>
        (⟨(z.1.1.1, z.1.2.1), congrArg Prod.fst z.2.eq⟩,
         ⟨(z.1.1.2, z.1.2.2), congrArg Prod.snd z.2.eq⟩)
      invFun := fun z =>
        ⟨((z.1.1.1, z.2.1.1), (z.1.1.2, z.2.1.2)), Prod.ext z.1.2.eq z.2.2.eq⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_prod, cp_card, cp_card, cp_card] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (X × Y) from Nat.card_pos)
  rw [h, Nat.card_prod]
  ring

/-- Exact conjugacy-class multiplicativity for elementwise-commuting coprime factors. -/
theorem kourovka_14_44.variants.commuting_factors_eq
    (G : Type) [Group G] [Finite G] (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B))
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Nat.card (ConjClasses G) =
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  let f : A × B →* G :=
    { toFun := fun p => (p.1 : G) * p.2
      map_one' := one_mul (1 : G)
      map_mul' := by
        rintro ⟨a, b⟩ ⟨c, d⟩
        change ((a : G) * c) * ((b : G) * d) =
          ((a : G) * b) * ((c : G) * d)
        simp only [mul_assoc]
        rw [← mul_assoc (c : G), hcomm c c.2 b b.2, mul_assoc] }
  have hc : Nat.card (A × B) = Nat.card G := by
    rw [Nat.card_prod, card_eq_mul_of_mul_univ_coprime G A B hmul hcop]
  exact (class_transfer f (cover hmul) hc).trans (class_prod A B)

private theorem central_coprime {X : Type*} [Group X] (x y c : X)
    {m n : ℕ} (hmn : m.Coprime n) (hx : x ^ m = 1) (hy : y ^ n = 1)
    (h : c * (y * x) = x * y) (hcx : Commute c x) (hcy : Commute c y) :
    c = 1 := by
  have hp (s t u : X) (e : s * t = u * s) (k : ℕ) :
      s * t ^ k = u ^ k * s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, e, mul_assoc]
  have ex := hp y (c * x) x (by
    rw [← mul_assoc, ← hcy.eq, mul_assoc, h]) m
  have ey := hp x y (c * y) (by rw [mul_assoc c, h]) n
  rw [hcx.mul_pow, hx, mul_one, one_mul] at ex
  rw [hcy.mul_pow, hy, mul_one, mul_one] at ey
  have em : c ^ m = 1 := mul_left_cancel (ex.trans (mul_one y).symm)
  have en : c ^ n = 1 := mul_right_cancel (ey.symm.trans (one_mul x).symm)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one em)
    (orderOf_dvd_of_pow_eq_one en)
  rw [show Nat.gcd m n = 1 from hmn] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

section
variable {G : Type*} [Group G]

open Group Subgroup in
private theorem nil_commute (hG : Group.IsNilpotent G) (a b : G)
    {m n : ℕ} (hmn : m.Coprime n) (ha : a ^ m = 1) (hb : b ^ n = 1) :
    a * b = b * a := by
  let c := a * b * (b * a)⁻¹
  have he : c * (b * a) = a * b := by simp [c, mul_assoc]
  have down (k : ℕ) : c ∈ upperCentralSeries G k → c = 1 := by
    induction k with
    | zero =>
      intro hc
      exact hc
    | succ k ih =>
      intro hc
      let H := upperCentralSeries G k
      let π := QuotientGroup.mk' H
      have hz (g : G) : Commute (π c) (π g) := by
        first
        | change π c ∈ Subgroup.center (G ⧸ H) at hc
          exact (Subgroup.mem_center_iff.mp hc (π g)).symm
        | have aux (u v : G) (huv : u * v * u⁻¹ * v⁻¹ ∈ H) :
              π u * π v = π v * π u := by
            have eq : π (u * v * u⁻¹ * v⁻¹) = 1 := by
              change u * v * u⁻¹ * v⁻¹ ∈ (QuotientGroup.mk' H).ker
              rwa [QuotientGroup.ker_mk']
            rw [map_mul, map_mul, map_mul, map_inv, map_inv,
              mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at eq
            exact eq
          have hg := (mem_upperCentralSeries_succ_iff.mp hc) g
          first
          | exact aux c g hg
          | exact (aux g c hg).symm
      have hq : π c = 1 := by
        apply central_coprime (π a) (π b) (π c) hmn
        · rw [← map_pow, ha, map_one]
        · rw [← map_pow, hb, map_one]
        · simpa only [map_mul] using congrArg π he
        · exact hz a
        · exact hz b
      apply ih
      change c ∈ (QuotientGroup.mk' H).ker at hq
      rw [QuotientGroup.ker_mk'] at hq
      exact hq
  obtain ⟨⟨k, hk⟩⟩ := hG
  have hc := down k (by rw [hk]; exact Subgroup.mem_top c)
  rw [hc, one_mul] at he
  exact he.symm
end

/-- Exact conjugacy-class multiplicativity for coprime factorizations of finite nilpotent groups. -/
theorem kourovka_14_44.variants.nilpotent_eq
    (G : Type) [Group G] [Finite G] (hG : Group.IsNilpotent G) (A B : Subgroup G)
    (hmul : (A : Set G) * (B : Set G) = Set.univ)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (ConjClasses G) =
      Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  apply kourovka_14_44.variants.commuting_factors_eq G A B hmul hcop
  intro a ha b hb
  have hp (S : Subgroup G) (x : G) (hx : x ∈ S) : x ^ Nat.card S = 1 := by
    letI := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card]
    have he : (⟨x, hx⟩ : S) ^ Fintype.card S = 1 := pow_card_eq_one
    have h1 := congrArg S.subtype he
    rw [map_pow, map_one] at h1
    simpa using h1
  exact nil_commute hG a b hcop (hp A a ha) (hp B b hb)

section Sharp
open DihedralGroup
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev D := DihedralGroup 30

private instance sharpDecEq : DecidableEq D
  | r i, r j =>
    if h : i = j then isTrue (congrArg r h)
    else isFalse (fun e => h (DihedralGroup.r.inj e))
  | sr i, sr j =>
    if h : i = j then isTrue (congrArg sr h)
    else isFalse (fun e => h (DihedralGroup.sr.inj e))
  | r _, sr _ => isFalse (by intro h; cases h)
  | sr _, r _ => isFalse (by intro h; cases h)

def rowA (i : Fin 6) : D :=
  match i.val with
  | 0 => r 0
  | 1 => r 10
  | 2 => r 20
  | 3 => sr 0
  | 4 => sr 10
  | _ => sr 20

def rowB (i : Fin 10) : D :=
  match i.val with
  | 0 => r 0
  | 1 => r 6
  | 2 => r 12
  | 3 => r 18
  | 4 => r 24
  | 5 => sr 1
  | 6 => sr 7
  | 7 => sr 13
  | 8 => sr 19
  | _ => sr 25

def tableGroup {n : ℕ} (w : Fin n → D)
    (ho : ∃ i, w i = 1)
    (hm : ∀ i j, ∃ k, w k = w i * w j)
    (hi : ∀ i, ∃ k, w k = (w i)⁻¹) : Subgroup D where
  carrier := Set.range w
  one_mem' := ho
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact hm i j
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact hi i

def DA : Subgroup D :=
  tableGroup rowA (by decide +kernel) (by decide +kernel) (by decide +kernel)

def DB : Subgroup D :=
  tableGroup rowB (by decide +kernel) (by decide +kernel) (by decide +kernel)

def repA (i : Fin 3) : Fin 6 :=
  match i.val with | 0 => 0 | 1 => 1 | _ => 3

def repB (i : Fin 4) : Fin 10 :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 5

private theorem table_bound {n k : ℕ} (w : Fin n → D) (S : Subgroup D)
    (hs : (S : Set D) = Set.range w) (p : Fin k → Fin n)
    (he : ∀ i, ∃ j t, w t * w (p j) = w i * w t) :
    Nat.card (ConjClasses S) ≤ k := by
  have hw (i : Fin n) : w i ∈ S := by
    change w i ∈ (S : Set D)
    rw [hs]
    exact ⟨i, rfl⟩
  let f : Fin k → ConjClasses S :=
    fun j => ConjClasses.mk (⟨w (p j), hw (p j)⟩ : S)
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := class_rep c
    have hx : (x : D) ∈ Set.range w := by rw [← hs]; exact x.2
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, t, ht⟩ := he i
    refine ⟨j, class_iff.mpr ⟨⟨w t, hw t⟩, Subtype.ext ?_⟩⟩
    change w t * w (p j) = (x : D) * w t
    rw [ht, hi]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f hf

private theorem table_cover : (DA : Set D) * (DB : Set D) = Set.univ := by
  have hr : ∀ i : ZMod 30, ∃ a b, rowA a * rowB b = r i := by decide +kernel
  have hs : ∀ i : ZMod 30, ∃ a b, rowA a * rowB b = sr i := by decide +kernel
  apply Set.eq_univ_of_forall
  intro x
  have hx : ∃ a b, rowA a * rowB b = x := by
    cases x with | r i => exact hr i | sr i => exact hs i
  obtain ⟨a, b, h⟩ := hx
  exact Set.mem_mul.mpr ⟨rowA a, ⟨a, rfl⟩, rowB b, ⟨b, rfl⟩, h⟩

def mark : D → ℕ
  | r i => min i.val (30 - i.val)
  | sr i => 16 + i.val % 2

def pick (i : Fin 18) : D :=
  let j : Fin 30 := ⟨i.val, Nat.lt_trans i.isLt (by decide : 18 < 30)⟩
  if i.val < 16 then r j else sr j

private theorem mark_conj (g x : D) : mark (g * x * g⁻¹) = mark x := by
  cases g <;> cases x <;> rename_i i j <;> revert i j <;> decide +kernel

private theorem table_lower : 18 ≤ Nat.card (ConjClasses D) := by
  have hp : ∀ i : Fin 18, mark (pick i) = i.val := by decide +kernel
  let f : Fin 18 → ConjClasses D := fun i => ConjClasses.mk (pick i)
  have hi : Function.Injective f := by
    intro i j e
    obtain ⟨g, hg⟩ := class_iff.mp e
    have he : g * pick i * g⁻¹ = pick j := by
      rw [hg, mul_assoc, mul_inv_cancel, mul_one]
    have h := mark_conj g (pick i)
    rw [he, hp, hp] at h
    exact Fin.ext h.symm
  letI : Finite (ConjClasses D) :=
    Finite.of_surjective (ConjClasses.mk : D → ConjClasses D) class_rep
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

/-- Sharpness witness in `DihedralGroup 30` showing coprimality cannot be dropped. -/
theorem exists_mul_univ_not_le_without_coprime :
    ∃ (G : Type) (_ : Group G), Finite G ∧
      ∃ A B : Subgroup G,
        (A : Set G) * (B : Set G) = Set.univ ∧
        Nat.card (ConjClasses A) * Nat.card (ConjClasses B) < Nat.card (ConjClasses G) := by
  refine ⟨D, inferInstance, inferInstance, DA, DB, table_cover, ?_⟩
  have ha := table_bound rowA DA rfl repA (by decide +kernel)
  have hb := table_bound rowB DB rfl repB (by decide +kernel)
  exact lt_of_le_of_lt (Nat.mul_le_mul ha hb)
    (lt_of_lt_of_le (by decide : 3 * 4 < 18) table_lower)

end Sharp

end Kourovka.«14.44»
