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

-- The local result concerns the location of the pair, even inside a
-- particular nontrivial orbit. The general existence theorem has a
-- separate Lean verification by Aires, Bai, Chan and Heilman,
-- hexagon:2612.03278v1. This file only submits a reduction and lemmas.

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

lemma rigid_of_order {P : Type} [Finite P] (R : P → P → Prop)
    (irr : ∀ x, ¬ R x x) (tot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (φ : P ≃ P) (inv : ∀ x y, R (φ x) (φ y) ↔ R x y) :
    ∀ x, φ x = x := by
  let D := fun x => {z | R z x}
  have inc (x y) (h : R x y) : (D x).ncard < (D y).ncard :=
    Set.ncard_lt_ncard ⟨fun z hz => tr z x y hz h, fun sub => irr x (sub h)⟩
  intro x
  have im : φ '' D x = D (φ x) := by
    ext z
    obtain ⟨u, rfl⟩ := φ.surjective z
    constructor
    · rintro ⟨v, hv, h⟩
      rw [φ.injective h] at hv
      exact (inv u x).mpr hv
    · exact fun h => ⟨u, (inv u x).mp h, rfl⟩
  have eq : (D (φ x)).ncard = (D x).ncard := by
    rw [← im, Set.ncard_image_of_injective _ φ.injective]
  by_contra h
  exact (tot _ _ h).elim (fun a => (inc _ _ a).ne eq) (fun a => (inc _ _ a).ne eq.symm)


lemma finite_extensions {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P)) : E.Finite := by
    apply Set.Finite.of_injOn (f := fun τ : OrderHom P ℕ => (τ : P → ℕ))
      (t := {f | ∀ i, f i ∈ Set.Icc 1 (Nat.card P)})
    · intro τ ht i
      rw [← (he τ).mp ht]
      exact ⟨i, rfl⟩
    · intro a _ b _ h
      exact DFunLike.coe_injective h
    · exact Set.Finite.pi' (fun _ => Set.finite_Icc _ _)

-- A purely numerical condition on comparisons. Only a one-sided
-- bound is needed, since both orientations are quantified over.
set_option maxHeartbeats 800000 in
lemma comparison_stability {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    {S : Type} [Finite S] (i : S ↪ P) (π : S ≃ S) (moved : ∃ a, π a ≠ a)
    (close : ∀ x y, 3 * {σ ∈ E | σ (i (π x)) < σ (i (π y))}.ncard ≤
      3 * {σ ∈ E | σ (i x) < σ (i y)}.ncard + E.ncard) :
    ∃ x y : S, (i x) ≠ (i y) ∧
      (({σ ∈ E | σ (i x) < σ (i y)}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3 : ℚ) (2/3) := by
  obtain ⟨σ, hσ⟩ := extension_exists P
  have ne : E.Nonempty := ⟨σ, (he σ).mpr hσ⟩
  have fin := finite_extensions he
  have inj (τ) (ht : τ ∈ E) : Function.Injective τ := by
    apply Set.injOn_univ.mp
    refine Set.injOn_of_ncard_image_eq ?_ (Set.finite_univ)
    rw [Set.image_univ, (he τ).mp ht, Set.ncard_Icc_nat, Set.ncard_univ]
    omega
  let A := fun x y : S => {τ ∈ E | τ (i x) < τ (i y)}
  let N := fun x y => (A x y).ncard
  let m := E.ncard
  have pos : 0 < m := (Set.ncard_pos fin).mpr ne
  have sub (x y) : A x y ⊆ E := fun _ h => h.1
  have sum (x y) (h : x ≠ y) : N x y + N y x = m := by
    have eq : A x y ∪ A y x = E := by
      refine Set.Subset.antisymm (Set.union_subset (sub _ _) (sub _ _)) ?_
      intro τ ht
      exact (lt_or_gt_of_ne ((inj τ ht).ne (i.injective.ne h))).imp (fun a => ⟨ht,a⟩) (fun b => ⟨ht,b⟩)
    have dis : Disjoint (A x y) (A y x) :=
      Set.disjoint_left.mpr fun _ a b => (lt_asymm a.2 b.2)
    exact (Set.ncard_union_eq dis (fin.subset (sub _ _)) (fin.subset (sub _ _))).symm.trans
      (congrArg Set.ncard eq)
  by_contra bad
  have gap (x y) : 3 * N x y < m ∨ 2 * m < 3 * N x y := by
    by_contra! g
    apply bad
    have hxy : x ≠ y := by
      rintro rfl
      have a : A x x = ∅ := by ext τ; simp [A]
      have z : N x x = 0 := by simp [N, a]
      omega
    refine ⟨x, y, i.injective.ne hxy, ?_⟩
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
      rcases lt_or_ge (τ (i y)) (τ (i x)) with t | t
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
  have inv (x y) : R (π x) (π y) ↔ R x y := by
    by_cases h : x = y
    · subst y
      exact iff_of_false (irr _) (irr _)
    have f : 3 * N (π x) (π y) ≤ 3 * N x y + m := close x y
    have b : 3 * N (π y) (π x) ≤ 3 * N y x + m := close y x
    have := sum x y h
    have := sum (π x) (π y) (π.injective.ne h)
    have := gap x y
    have := gap (π x) (π y)
    unfold R
    omega
  obtain ⟨a, ha⟩ := moved
  exact ha (rigid_of_order R irr tot tr π inv a)

lemma relabel_le {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃ P) {C B : Set (OrderHom P ℕ)}
    (src : C ⊆ {σ ∈ E | Monotone (fun a => σ (φ a))}) (dst : B ⊆ E)
    (image : ∀ σ ∈ C, ∀ τ ∈ E, (∀ a, τ a = σ (φ a)) → τ ∈ B) :
    C.ncard ≤ B.ncard := by
  classical
  have fin := finite_extensions he
  let F := fun σ : OrderHom P ℕ =>
    if h : Monotone (fun a => σ (φ a)) then (⟨fun a => σ (φ a), h⟩ : OrderHom P ℕ) else σ
  have eval (σ) (h : σ ∈ C) (a) : F σ a = σ (φ a) := by
    unfold F
    rw [dif_pos (src h).2]
    rfl
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (fin.subset dst)
  · intro σ h
    apply image σ h _ _ (eval σ h)
    rw [he, ← (he σ).mp (src h).1]
    ext n
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨φ a, (eval σ h a).symm⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,rfl⟩ := φ.surjective a
      exact ⟨b, eval σ h b⟩
  · intro σ h τ k e
    ext a
    obtain ⟨b,rfl⟩ := φ.surjective a
    rw [← eval σ h, ← eval τ k, e]

-- Relabel the successful extensions by precomposition. Distinct
-- extensions stay distinct, so only failed relabellings can be lost.
lemma vote_loss {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃ P) (x y : P) :
    {σ ∈ E | σ (φ x) < σ (φ y)}.ncard ≤ {σ ∈ E | σ x < σ y}.ncard + (E \ {σ ∈ E | Monotone (fun a => σ (φ a))}).ncard := by
  classical
  have fin := finite_extensions he
  let A := {σ ∈ E | σ (φ x) < σ (φ y)}
  let B := {σ ∈ E | σ x < σ y}
  let C := A ∩ {σ ∈ E | Monotone (fun a => σ (φ a))}
  have small : C.ncard ≤ B.ncard := by
    apply relabel_le he φ (fun _ h => h.2) (fun _ h => h.1)
    intro σ h τ k ev
    refine ⟨k, ?_⟩
    rw [ev, ev]
    exact h.1.2
  have cover : A ⊆ C ∪ (E \ {σ ∈ E | Monotone (fun a => σ (φ a))}) := by
    intro σ h
    by_cases t : σ ∈ {σ ∈ E | Monotone (fun a => σ (φ a))}
    · exact Or.inl ⟨h,t⟩
    · exact Or.inr ⟨h.1,t⟩
  have cf : C.Finite := fin.subset fun _ h => h.1.1
  exact (Set.ncard_le_ncard cover (cf.union fin.diff)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right small _))

/-- A nontrivial permutation preserving at least two thirds of the
extensions forces a balanced pair in any invariant subset it moves. -/
lemma local_symmetry {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃ P) (overlap : 2 * E.ncard ≤ 3 * ({σ ∈ E | Monotone (fun a => σ (φ a))}).ncard)
    {S : Type} [Finite S] (i : S ↪ P) (π : S ≃ S)
    (action : ∀ x, φ (i x) = i (π x)) (moved : ∃ a, π a ≠ a) :
    ∃ x y : S, (i x) ≠ (i y) ∧
      (({σ ∈ E | σ (i x) < σ (i y)}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3 : ℚ) (2/3) := by
  apply comparison_stability he i π moved
  intro x y
  rw [← action, ← action]
  have sub : {σ ∈ E | Monotone (fun a => σ (φ a))} ⊆ E := fun _ h => h.1
  have := Set.ncard_diff_add_ncard_of_subset sub (finite_extensions he)
  have := vote_loss he φ (i x) (i y)
  omega

lemma approximate_symmetry {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (φ : P ≃ P) (moved : ∃ a, φ a ≠ a)
    (overlap : 2 * E.ncard ≤ 3 * ({σ ∈ E | Monotone (fun a => σ (φ a))}).ncard) :
    ∃ x y : P, x ≠ y ∧
      (({σ ∈ E | σ x < σ y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3 : ℚ) (2/3) :=
  local_symmetry he φ overlap (Function.Embedding.refl P) φ (fun _ => rfl) moved


/-- Sufficient local checks for a transposition of ranks. -/
lemma swap_ok {P : Type} [PartialOrder P] [DecidableEq P] (σ : OrderHom P ℕ) (a b : P) (ab : ¬ a ≤ b) (ba : ¬ b ≤ a)
    (da : ∀ t, t < a → σ t ≤ σ b) (db : ∀ t, t < b → σ t ≤ σ a)
    (ua : ∀ t, a < t → σ b ≤ σ t) (ub : ∀ t, b < t → σ a ≤ σ t) :
    Monotone (fun t => σ (Equiv.swap a b t)) := by
  intro u v h
  dsimp only
  rcases h.eq_or_lt with e | lt
  · rw [e]
  by_cases p : u = a
  · subst u
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne lt.ne' (fun e : v = b => ab (e ▸ h))]
    exact ua v lt
  by_cases q : u = b
  · subst u
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (fun e : v = a => ba (e ▸ h)) lt.ne']
    exact ub v lt
  rw [Equiv.swap_apply_of_ne_of_ne p q]
  by_cases r : v = a
  · subst v
    rw [Equiv.swap_apply_left]
    exact da u lt
  by_cases t : v = b
  · subst v
    rw [Equiv.swap_apply_right]
    exact db u lt
  rw [Equiv.swap_apply_of_ne_of_ne r t]
  exact σ.monotone h

/-- Quantitative bound with no threshold assumption. The count in
each direction is at least half the number of successful swaps. -/
lemma swap_bound {P : Type} [Finite P] [PartialOrder P] [DecidableEq P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (x y : P) (h : x ≠ y) :
    ({σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))}).ncard ≤ 2 * {σ ∈ E | σ x < σ y}.ncard ∧
    2 * {σ ∈ E | σ x < σ y}.ncard + ({σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))}).ncard ≤ 2 * E.ncard := by
    have hv := vote_loss he (Equiv.swap x y) x y
    have hv' := vote_loss he (Equiv.swap x y) y x
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hv hv'
    have sub : {σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))} ⊆ E := fun _ t => t.1
    have := Set.ncard_diff_add_ncard_of_subset sub (finite_extensions he)
    have sum : {σ ∈ E | σ x < σ y}.ncard + {σ ∈ E | σ y < σ x}.ncard = E.ncard := by
      let A := {σ ∈ E | σ x < σ y}
      let B := {σ ∈ E | σ y < σ x}
      have fin := finite_extensions he
      have d : Disjoint A B := Set.disjoint_left.mpr fun _ a b => lt_asymm a.2 b.2
      have u : A ∪ B = E := by
        refine Set.Subset.antisymm (Set.union_subset (fun _ t => t.1) (fun _ t => t.1)) ?_
        intro σ hs
        have inj : Function.Injective σ := by
          apply Set.injOn_univ.mp
          refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
          rw [Set.image_univ, (he σ).mp hs, Set.ncard_Icc_nat, Set.ncard_univ]
          omega
        exact (lt_or_gt_of_ne (inj.ne h)).imp (fun t => ⟨hs,t⟩) (fun t => ⟨hs,t⟩)
      exact (Set.ncard_union_eq d (fin.subset fun _ t => t.1)
        (fin.subset fun _ t => t.1)).symm.trans (congrArg Set.ncard u)
    omega

/-- If a transposition succeeds often enough, its two endpoints
themselves form a balanced pair. -/
lemma balanced_swap {P : Type} [Finite P] [PartialOrder P] [DecidableEq P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (x y : P) (h : x ≠ y)
    (overlap : 2 * E.ncard ≤ 3 * ({σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))}).ncard) :
    x ≠ y ∧
      (({σ ∈ E | σ x < σ y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3 : ℚ) (2/3) := by
    obtain ⟨lower, upper⟩ := swap_bound he x y h
    obtain ⟨σ,hs⟩ := extension_exists P
    have hp : 0 < E.ncard := (Set.ncard_pos (finite_extensions he)).mpr ⟨σ,(he σ).mpr hs⟩
    have a : (E.ncard : ℚ) ≤ 3 * {σ ∈ E | σ x < σ y}.ncard := by exact_mod_cast (show E.ncard ≤ 3 * {σ ∈ E | σ x < σ y}.ncard by omega)
    have b : 3 * ({σ ∈ E | σ x < σ y}.ncard : ℚ) ≤ 2 * E.ncard := by exact_mod_cast (show 3 * {σ ∈ E | σ x < σ y}.ncard ≤ 2 * E.ncard by omega)
    have p : (0 : ℚ) < E.ncard := by exact_mod_cast hp
    exact ⟨h, (le_div_iff₀ p).mpr (by linarith), (div_le_iff₀ p).mpr (by linarith)⟩

-- The balanced pair conclusion here is Zaguia, arXiv:1610.00809, Theorem 3(i).
/-- A structural certificate. The strict predecessors of x and y
coincide. The strict successors of x consist of those of y plus z.
No hypothesis on the number of extensions is needed. -/
lemma one_extra_successor_overlap {P : Type} [Finite P] [PartialOrder P] [DecidableEq P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (x y z : P) (xz : x < z) (yz : ¬ y ≤ z)
    (down : ∀ t, t < x ↔ t < y)
    (up : ∀ t, x < t ↔ y < t ∨ t = z) :
    2 * E.ncard ≤ 3 * ({σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))}).ncard := by
  have xy : ¬ x ≤ y := by
    intro h
    rcases h.eq_or_lt with e | l
    · exact yz (e ▸ xz.le)
    · exact lt_irrefl _ ((down x).mpr l)
  have yx : ¬ y ≤ x := fun h => yz (h.trans xz.le)
  have zy : ¬ z ≤ y := fun h => xy (xz.le.trans h)
  have fin := finite_extensions he
  have strict (σ) (h : σ ∈ E) : StrictMono σ := by
    have inj : Function.Injective σ := by
      apply Set.injOn_univ.mp
      refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
      rw [Set.image_univ, (he σ).mp h, Set.ncard_Icc_nat, Set.ncard_univ]
      omega
    exact fun _ _ l => lt_of_le_of_ne (σ.monotone l.le) (inj.ne l.ne)
  have ok (σ : OrderHom P ℕ) (h : σ y ≤ σ z) :
      Monotone (fun t => σ (Equiv.swap x y t)) := by
    apply swap_ok σ x y xy yx
    · exact fun t l => σ.monotone ((down t).mp l).le
    · exact fun t l => σ.monotone ((down t).mpr l).le
    · intro t l
      rcases (up t).mp l with a | rfl
      · exact σ.monotone a.le
      · exact h
    · exact fun t l => σ.monotone ((up t).mpr (Or.inl l)).le
  -- Every failure has x before z before y. Move y before z,
  -- then exchange x and y to obtain two disjoint sets of successes.
  let G := {σ ∈ E | Monotone (fun a => σ ((Equiv.swap x y) a))}
  let D := E \ G
  let A := {σ ∈ E | σ x < σ y ∧ σ y < σ z}
  let B := {σ ∈ E | σ y < σ x}
  have ag : A ⊆ G := fun σ h => ⟨h.1, ok σ h.2.2.le⟩
  have bg : B ⊆ G := fun σ h => ⟨h.1, ok σ (h.2.le.trans (σ.monotone xz.le))⟩
  have da : D.ncard ≤ A.ncard := by
    have fail (σ) (h : σ ∈ D) : σ z < σ y :=
      lt_of_not_ge fun k => h.2 ⟨h.1, ok σ k⟩
    have src : D ⊆ {σ ∈ E | Monotone (fun a => σ ((Equiv.swap z y) a))} := by
      intro σ h
      refine ⟨h.1, swap_ok σ z y zy yz ?_ ?_ ?_ ?_⟩
      · exact fun _ l => (σ.monotone l.le).trans (fail σ h).le
      · exact fun t l => σ.monotone (((down t).mpr l).trans xz).le
      · intro t l
        rcases (up t).mp (xz.trans l) with a | e
        · exact σ.monotone a.le
        · exact (l.ne' e).elim
      · exact fun _ l => (fail σ h).le.trans (σ.monotone l.le)
    apply relabel_le he _ src (fun _ h => h.1)
    intro σ h τ k ev
    refine ⟨k, ?_⟩
    rw [ev x, ev y, ev z, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne xz.ne (ne_of_not_le xy)]
    exact ⟨strict σ h.1 xz, fail σ h⟩
  have ab : A.ncard ≤ B.ncard := by
    apply relabel_le he _ ag (fun _ h => h.1)
    intro σ h τ k ev
    refine ⟨k, ?_⟩
    rw [ev y, ev x, Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact h.2.1
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ a b => lt_asymm a.2.1 b.2
  have ge : G ⊆ E := fun _ h => h.1
  have gf := fin.subset ge
  have both := Set.ncard_le_ncard (Set.union_subset ag bg) gf
  rw [Set.ncard_union_eq dis (gf.subset ag) (gf.subset bg)] at both
  have count : D.ncard + G.ncard = E.ncard := Set.ncard_diff_add_ncard_of_subset ge fin
  change 2 * E.ncard ≤ 3 * G.ncard
  omega


lemma one_extra_successor {P : Type} [Finite P] [PartialOrder P]
    {E : Set (OrderHom P ℕ)}
    (he : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P))
    (x y z : P) (xz : x < z) (yz : ¬ y ≤ z)
    (down : ∀ t, t < x ↔ t < y)
    (up : ∀ t, x < t ↔ y < t ∨ t = z) :
    x ≠ y ∧
      (({σ ∈ E | σ x < σ y}.ncard : ℚ) / E.ncard) ∈ Set.Icc (1/3 : ℚ) (2/3) := by
  classical
  exact balanced_swap he x y (fun e => yz (e ▸ xz.le))
    (one_extra_successor_overlap he x y z xz yz down up)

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
  have fin := finite_extensions he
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
  -- Exact automorphisms preserve every extension. Recover rigidity
  -- as a special case of the overlap bound.
  have rigid (φ : P ≃o P) (x : P) : φ x = x := by
    by_contra hx
    have allGood : {τ ∈ E | Monotone (fun a => τ (φ.toEquiv a))} = E := by
      ext τ
      exact ⟨fun h => h.1, fun h => ⟨h, τ.monotone.comp φ.monotone⟩⟩
    obtain ⟨u,v,_,huv⟩ := approximate_symmetry he φ.toEquiv ⟨x,hx⟩ (by rw [allGood]; omega)
    exact bad ⟨u,v,huv⟩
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
