import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H2.R2 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H2
-- Credit: Ali Reza Motavalli (@alirezmota-zo)

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R2

-- A counterexample has a strict majority order. Every automorphism
-- preserves that order. A reversal fixing two points gives a tied pair.
-- Related rigidity argument in the sibling reduction by @danwahl.
-- H1 treats rigid posets without a reversal.
def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    ¬ Std.Total (α := P) (· ≤ ·) →
    (∀ φ : P ≃o P, ∀ x, φ x = x) →
    (¬ ∃ φ : P ≃ P, ∀ a b, φ a ≤ φ b ↔ b ≤ a) →
    ∀ E : Set (OrderHom P ℕ),
    (∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
    E.Nonempty →
    let N := fun x y : P => {σ ∈ E | σ x < σ y}.ncard
    let R := fun x y : P => E.ncard < 2 * N x y
    (∀ x y, x ≠ y → R x y ∨ R y x) →
    (∀ x y z, R x y → R y z → R x z) →
    ∃ x y, R x y ∧ 3 * N x y ≤ 2 * E.ncard

-- H2 treats rigid posets with an involutive reversal fixing at most one point.
def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    ¬ Std.Total (α := P) (· ≤ ·) →
    (∀ φ : P ≃o P, ∀ x, φ x = x) →
    ∀ φ : P ≃ P, (∀ a b, φ a ≤ φ b ↔ b ≤ a) →
    (∀ x, φ (φ x) = x) →
    (∀ x y, φ x = x → φ y = y → x = y) →
    ∀ E : Set (OrderHom P ℕ),
    (∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
    E.Nonempty →
    let N := fun x y : P => {σ ∈ E | σ x < σ y}.ncard
    let R := fun x y : P => E.ncard < 2 * N x y
    (∀ x y, x ≠ y → R x y ∨ R y x) →
    (∀ x y z, R x y → R y z → R x z) →
    ∃ x y, R x y ∧ 3 * N x y ≤ 2 * E.ncard

lemma rigid_of_order {P : Type} [Finite P] [PartialOrder P] (R : P → P → Prop)
    (irr : ∀ x, ¬ R x x) (tot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (inv : ∀ φ : P ≃o P, ∀ x y, R (φ x) (φ y) ↔ R x y) :
    ∀ φ : P ≃o P, ∀ x, φ x = x := by
  let D := fun x => {z | R z x}
  have inc (x y) (h : R x y) : (D x).ncard < (D y).ncard :=
    Set.ncard_lt_ncard ⟨fun z hz => tr z x y hz h, fun sub => irr x (sub h)⟩
  intro φ x
  have im : φ '' D x = D (φ x) := by
    ext z
    obtain ⟨u, rfl⟩ := φ.surjective z
    constructor
    · rintro ⟨v, hv, h⟩
      rw [φ.injective h] at hv
      exact (inv φ u x).mpr hv
    · exact fun h => ⟨u, (inv φ u x).mp h, rfl⟩
  have eq : (D (φ x)).ncard = (D x).ncard := by
    rw [← im, Set.ncard_image_of_injective _ φ.injective]
  by_contra h
  exact (tot _ _ h).elim (fun a => (inc _ _ a).ne eq) (fun a => (inc _ _ a).ne eq.symm)

lemma votes {P : Type} [Finite P] [PartialOrder P] (E : Set (OrderHom P ℕ))
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃o P) (x y : P) :
    {σ ∈ E | σ (φ x) < σ (φ y)}.ncard = {σ ∈ E | σ x < σ y}.ncard := by
  let F := fun (ψ : P ≃o P) (σ : OrderHom P ℕ) => σ.comp (⟨ψ, ψ.monotone⟩ : OrderHom P P)
  have mem (ψ : P ≃o P) (σ) (h : σ ∈ E) : F ψ σ ∈ E := by
    rw [he, ← (he σ).mp h]
    ext n
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ψ a, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := ψ.surjective a
      exact ⟨b, rfl⟩
  refine Set.ncard_congr (fun σ _ => F φ σ) (fun σ h => ⟨mem φ σ h.1, h.2⟩) ?_ ?_
  · intro σ τ _ _ h
    ext a
    obtain ⟨b, rfl⟩ := φ.surjective a
    exact congrArg (fun f : OrderHom P ℕ => f b) h
  · intro τ h
    have e : F φ (F φ.symm τ) = τ := by
      ext a
      change τ (φ.symm (φ a)) = τ a
      rw [φ.symm_apply_apply]
    refine ⟨F φ.symm τ, ⟨mem _ _ h.1, ?_⟩, e⟩
    change F φ (F φ.symm τ) x < F φ (F φ.symm τ) y
    rw [e]
    exact h.2

lemma extension_exists (P : Type) [Finite P] [PartialOrder P] :
    ∃ σ : OrderHom P ℕ, Set.range σ = Set.Icc 1 (Nat.card P) := by
  let _ : Finite (LinearExtension P) := inferInstanceAs (Finite P)
  let D := fun x : P => Set.Iic (toLinearExtension x)
  let f : OrderHom P ℕ :=
    ⟨fun x => (D x).ncard, fun _ _ h =>
      Set.ncard_le_ncard (Set.Iic_subset_Iic.mpr (toLinearExtension.monotone h))⟩
  have inc (x y : P) (h : toLinearExtension x < toLinearExtension y) : f x < f y :=
    Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h)
  have inj : Function.Injective f := by
    intro x y eq
    rcases lt_trichotomy (toLinearExtension x) (toLinearExtension y) with h | h | h
    · exact ((inc _ _ h).ne eq).elim
    · exact h
    · exact ((inc _ _ h).ne eq.symm).elim
  refine ⟨f, Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_Icc _ _)⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(Set.ncard_pos (Set.toFinite (D x))).mpr ⟨toLinearExtension x, Set.mem_Iic.mpr (le_refl _)⟩,
      Set.ncard_le_card (D x)⟩
  · rw [Set.ncard_Icc_nat, Set.ncard_range_of_injective inj]
    omega

-- Reflect ranks and precompose with a reversal. Its inverse uses the inverse reversal.
lemma reverse_votes {P : Type} [Finite P] [PartialOrder P] (E : Set (OrderHom P ℕ))
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃ P) (rev : ∀ a b, φ a ≤ φ b ↔ b ≤ a)
    (x y : P) (fx : φ x = x) (fy : φ y = y) :
    {σ ∈ E | σ x < σ y}.ncard = {σ ∈ E | σ y < σ x}.ncard := by
  let n := Nat.card P
  have bound (σ) (h : σ ∈ E) (a) : 1 ≤ σ a ∧ σ a ≤ n := by
    change σ a ∈ Set.Icc 1 (Nat.card P)
    rw [← (he σ).mp h]
    exact ⟨a, rfl⟩
  have r : Antitone φ := fun _ _ h => (rev _ _).mpr h
  have ri : Antitone φ.symm := by
    intro a b h
    apply (rev _ _).mp
    simpa using h
  let F := fun (ψ : P ≃ P) (p : Antitone ψ) (σ : OrderHom P ℕ) =>
    (⟨fun a => n + 1 - σ (ψ a), fun _ _ h => Nat.sub_le_sub_left (σ.monotone (p h)) _⟩ :
      OrderHom P ℕ)
  have mem (ψ : P ≃ P) (p : Antitone ψ) (σ) (h : σ ∈ E) : F ψ p σ ∈ E := by
    rw [he]
    ext i
    constructor
    · rintro ⟨a, rfl⟩
      have := bound σ h (ψ a)
      change 1 ≤ n + 1 - σ (ψ a) ∧ n + 1 - σ (ψ a) ≤ n
      omega
    · intro hi
      change 1 ≤ i ∧ i ≤ n at hi
      have t : n + 1 - i ∈ Set.range σ := by
        rw [(he σ).mp h]
        change 1 ≤ n + 1 - i ∧ n + 1 - i ≤ n
        omega
      obtain ⟨a, ha⟩ := t
      refine ⟨ψ.symm a, ?_⟩
      change n + 1 - σ (ψ (ψ.symm a)) = i
      rw [ψ.apply_symm_apply, ha]
      omega
  have back (σ) (h : σ ∈ E) : F φ.symm ri (F φ r σ) = σ := by
    ext a
    change n + 1 - (n + 1 - σ (φ (φ.symm a))) = σ a
    rw [φ.apply_symm_apply]
    have := bound σ h a
    omega
  refine Set.ncard_congr (fun σ _ => F φ r σ) ?_ ?_ ?_
  · intro σ h
    refine ⟨mem φ r σ h.1, ?_⟩
    change n + 1 - σ (φ y) < n + 1 - σ (φ x)
    rw [fx, fy]
    have := bound σ h.1 y
    have t : σ x < σ y := h.2
    omega
  · intro σ τ h k eq
    exact (back σ h.1).symm.trans ((congrArg (F φ.symm ri) eq).trans (back τ k.1))
  · intro τ h
    refine ⟨F φ.symm ri τ, ⟨mem φ.symm ri τ h.1, ?_⟩, ?_⟩
    · change n + 1 - τ (φ.symm x) < n + 1 - τ (φ.symm y)
      rw [φ.symm_apply_eq.mpr fx.symm, φ.symm_apply_eq.mpr fy.symm]
      have := bound τ h.1 x
      have t : τ y < τ x := h.2
      omega
    · ext a
      change n + 1 - (n + 1 - τ (φ.symm (φ a))) = τ a
      rw [φ.symm_apply_apply]
      have := bound τ h.1 a
      omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2.H2 := by
  intro h₁ h₂ P _ _ nt _ E he
  obtain ⟨σ, hσ⟩ := extension_exists P
  have ne : E.Nonempty := ⟨σ, (he σ).mpr hσ⟩
  have fin : E.Finite := by
    apply Set.Finite.of_injOn (f := fun τ : OrderHom P ℕ => (τ : P → ℕ))
      (t := {f | ∀ i, f i ∈ Set.Icc 1 (Nat.card P)})
    · intro τ ht i
      rw [← (he τ).mp ht]
      exact ⟨i, rfl⟩
    · intro a _ b _ h
      exact DFunLike.coe_injective h
    · exact Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  have inj (τ) (ht : τ ∈ E) : Function.Injective τ := by
    apply Set.injOn_univ.mp
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_univ)
    rw [Set.image_univ, (he τ).mp ht, Set.ncard_Icc_nat, Set.ncard_univ]
    omega
  let A := fun x y : P => {τ ∈ E | τ x < τ y}
  let N := fun x y => (A x y).ncard
  let m := E.ncard
  have pos : 0 < m := (Set.ncard_pos fin).mpr ne
  have sub (x y) : A x y ⊆ E := fun _ h => h.1
  have sum (x y) (h : x ≠ y) : N x y + N y x = m := by
    have eq : A x y ∪ A y x = E := by
      refine Set.Subset.antisymm (Set.union_subset (sub _ _) (sub _ _)) ?_
      intro τ ht
      exact (lt_or_gt_of_ne ((inj τ ht).ne h)).imp (fun a => ⟨ht,a⟩) (fun b => ⟨ht,b⟩)
    have dis : Disjoint (A x y) (A y x) :=
      Set.disjoint_left.mpr fun _ a b => (lt_asymm a.2 b.2)
    exact (Set.ncard_union_eq dis (fin.subset (sub _ _)) (fin.subset (sub _ _))).symm.trans
      (congrArg Set.ncard eq)
  by_contra bad
  have gap (x y) : 3 * N x y < m ∨ 2 * m < 3 * N x y := by
    by_contra! g
    apply bad
    refine ⟨x, y, ?_⟩
    change (N x y : ℚ) / m ∈ Set.Icc (1/3 : ℚ) (2/3)
    have mp : (0 : ℚ) < m := by exact_mod_cast pos
    have a : (m : ℚ) ≤ 3 * N x y := by exact_mod_cast g.1
    have b : 3 * (N x y : ℚ) ≤ 2 * m := by exact_mod_cast g.2
    exact ⟨(le_div_iff₀ mp).mpr (by linarith), (div_le_iff₀ mp).mpr (by linarith)⟩
  let R := fun x y => m < 2 * N x y
  have irr (x) : ¬ R x x := by
    have a : A x x = ∅ := by ext τ; simp [A]
    simp [R, N, a]
  have tot (x y) (h : x ≠ y) : R x y ∨ R y x := by
    unfold R
    have := sum x y h
    have := gap x y
    omega
  -- If x beats y and y beats z, every extension placing z before x
  -- must reverse at least one of those two comparisons.
  have tr (x y z) (a : R x y) (b : R y z) : R x z := by
    have xy : x ≠ y := by rintro rfl; exact irr _ a
    have yz : y ≠ z := by rintro rfl; exact irr _ b
    have xz : x ≠ z := by
      rintro rfl
      unfold R at a b
      have := sum x y xy
      omega
    have cov : A z x ⊆ A y x ∪ A z y := by
      intro τ h
      rcases lt_or_ge (τ y) (τ x) with t | t
      · exact Or.inl ⟨h.1,t⟩
      · exact Or.inr ⟨h.1,h.2.trans_le t⟩
    have low : N z x ≤ N y x + N z y :=
      (Set.ncard_le_ncard cov ((fin.subset (sub _ _)).union (fin.subset (sub _ _)))).trans
        (Set.ncard_union_le _ _)
    unfold R at *
    have := sum x y xy
    have := sum y z yz
    have := sum x z xz
    have := gap x y
    have := gap y z
    have := gap x z
    omega
  have inv (φ : P ≃o P) (x y) : R (φ x) (φ y) ↔ R x y := by
    have h : N (φ x) (φ y) = N x y := votes E he φ x y
    unfold R
    rw [h]
  have rigid := rigid_of_order R irr tot tr inv
  have win : ∃ x y, R x y ∧ 3 * N x y ≤ 2 * m := by
    by_cases sd : ∃ φ : P ≃ P, ∀ a b, φ a ≤ φ b ↔ b ≤ a
    · obtain ⟨φ, rev⟩ := sd
      have invol (x) : φ (φ x) = x := by
        let sq : P ≃o P := { toEquiv := φ.trans φ,
                              map_rel_iff' := by
                                intro a b
                                change φ (φ a) ≤ φ (φ b) ↔ a ≤ b
                                rw [rev, rev] }
        exact rigid sq x
      have fixed (x y) (fx : φ x = x) (fy : φ y = y) : x = y := by
        by_contra h
        have e : N x y = N y x := reverse_votes E he φ rev x y fx fy
        have := sum x y h
        have q := tot x y h
        unfold R at q
        omega
      exact h₂ P nt rigid φ rev invol fixed E he ne tot tr
    · exact h₁ P nt rigid sd E he ne tot tr
  obtain ⟨x, y, a, b⟩ := win
  change m < 2 * N x y at a
  change 3 * N x y ≤ 2 * m at b
  have := gap x y
  omega

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R2
