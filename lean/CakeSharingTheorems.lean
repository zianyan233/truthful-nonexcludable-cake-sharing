import Mathlib

/-!
# Strict incentives and egalitarian welfare in cake sharing

The report domain is the one used in MO-386375. Length is Lebesgue measure
restricted to the unit interval.
-/

open Set MeasureTheory
open scoped symmDiff

namespace CakeSharing

/-- A nonempty finite union of nondegenerate closed subintervals of the unit interval. -/
def IsU (S : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, p.1 < p.2) ∧
    (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧ S = ⋃ p ∈ s, Set.Icc p.1 p.2

private abbrev unitSet := Icc (0 : ℝ) 1
private noncomputable abbrev μ : Measure ℝ := volume.restrict unitSet

/-- The Lebesgue length of the part of a set inside the cake. -/
noncomputable def len (S : Set ℝ) : ℝ := μ.real S

private instance : IsFiniteMeasure μ := ⟨by simp [Real.volume_Icc]⟩

theorem IsU.of_Icc {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsU (Icc a b) := by
  refine ⟨{(a, b)}, by simp, ?_, ?_, by simp⟩
  · simpa using hab
  · simpa using And.intro ha hb

theorem IsU.subset_unit {S : Set ℝ} (hS : IsU S) : S ⊆ Icc (0 : ℝ) 1 := by
  obtain ⟨s, _, _, hbounds, rfl⟩ := hS
  refine iUnion_subset fun p => iUnion_subset fun hp => ?_
  exact Icc_subset_Icc (hbounds p hp).1 (hbounds p hp).2

theorem IsU.measurableSet {S : Set ℝ} (hS : IsU S) : MeasurableSet S := by
  obtain ⟨s, _, _, _, rfl⟩ := hS
  exact MeasurableSet.biUnion s.finite_toSet.countable fun p _ => measurableSet_Icc

theorem IsU.union {S T : Set ℝ} (hS : IsU S) (hT : IsU T) : IsU (S ∪ T) := by
  classical
  obtain ⟨s, hs, hslt, hsbounds, rfl⟩ := hS
  obtain ⟨t, _, htlt, htbounds, rfl⟩ := hT
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hslt p) (htlt p)
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hsbounds p) (htbounds p)
  · exact (Finset.set_biUnion_union _ _ _).symm

private theorem len_mono {S T : Set ℝ} (h : S ⊆ T) : len S ≤ len T :=
  measureReal_mono h

private theorem len_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    len (Icc a b) = b - a := by
  rw [len, measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)]

/-- T3. Both strict incentive conditions fail at a fixed opponent report.
Only the outcome at the full-cake report needs to be admissible. -/
theorem strict_dsic_impossible (e : ℝ) (_he₀ : 0 < e) (he₁ : e < 1) (B : Set ℝ)
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hvalid : IsU (f (Icc (0 : ℝ) 1) B)) (hbudget : len (f (Icc (0 : ℝ) 1) B) ≤ e) :
    (¬ ∀ A X, IsU A → IsU X → 0 < len (symmDiff X A) →
      len (f X B ∩ A) < len (f A B ∩ A)) ∧
    (¬ ∀ A X, IsU A → IsU X → X ≠ A →
      len (f X B ∩ A) < len (f A B ∩ A)) := by
  let A := f unitSet B
  have hunit : IsU unitSet := IsU.of_Icc zero_lt_one le_rfl le_rfl
  have hlen : len unitSet = 1 := by rw [len_Icc le_rfl le_rfl zero_le_one, sub_zero]
  have hdiff : 0 < len (symmDiff unitSet A) := by
    rw [symmDiff_comm, symmDiff_of_le hvalid.subset_unit]
    have hsplit : len (unitSet \ A) + len (unitSet ∩ A) = len unitSet :=
      measureReal_sdiff_add_inter hvalid.measurableSet
    rw [inter_eq_right.mpr hvalid.subset_unit, hlen] at hsplit
    change len A ≤ e at hbudget
    linarith
  have hne : unitSet ≠ A := by
    intro heq
    rw [heq, symmDiff_self] at hdiff
    simp [len] at hdiff
  have hpayoff : len (f A B ∩ A) ≤ len (f unitSet B ∩ A) := by
    change len (f A B ∩ A) ≤ len (A ∩ A)
    simpa using (len_mono (S := f A B ∩ A) (T := A) inter_subset_right)
  exact ⟨fun h => (not_lt_of_ge hpayoff) (h A unitSet hvalid hunit hdiff),
    fun h => (not_lt_of_ge hpayoff) (h A unitSet hvalid hunit hne)⟩

/-- The egalitarian benchmark, expressed using the shared and exclusive lengths. -/
noncomputable def optEgal (e : ℝ) (A B : Set ℝ) : ℝ :=
  let shared := min e (len (A ∩ B))
  shared + min ((e - shared) / 2) (min (len (A \ B)) (len (B \ A)))

private theorem optEgal_with_half {e : ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hlenA : 1 / 2 ≤ len A)
    (hlenB : len B = 1 / 2) (hcap : len (A ∩ B) ≤ e) :
    optEgal e A B = min (1 / 2) ((e + len (A ∩ B)) / 2) := by
  have hsplitA : len (A \ B) + len (A ∩ B) = len A :=
    measureReal_sdiff_add_inter hB
  have hsplitB : len (B \ A) + len (A ∩ B) = len B := by
    rw [inter_comm A B]
    exact measureReal_sdiff_add_inter hA
  have hdiff : len (B \ A) ≤ len (A \ B) := by linarith
  rw [optEgal, min_eq_right hcap, min_eq_right hdiff, add_min, min_comm]
  congr 1 <;> linarith

private theorem len_union_of_null_inter {S T : Set ℝ} (hT : MeasurableSet T)
    (hnull : len (S ∩ T) = 0) : len (S ∪ T) = len S + len T := by
  have h : len (S ∪ T) + len (S ∩ T) = len S + len T := measureReal_union_add_inter hT
  simpa [hnull] using h

private theorem approximation_bound {e α : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    (h : α * min (1 / 2) (e * (1 + α / 2) / 2) ≤ e - α * e / 2) :
    α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * e / (1 + e)) := by
  rcases le_total (1 / 2) (e * (1 + α / 2) / 2) with hmin | hmin
  · rw [min_eq_left hmin] at h
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (by linarith : 0 < 1 + e)).mpr
    linarith
  · rw [min_eq_right hmin] at h
    have hprod : 0 ≤ e * (4 - (α ^ 2 + 4 * α)) := by nlinarith only [h]
    have hpoly : 0 ≤ 4 - (α ^ 2 + 4 * α) := (mul_nonneg_iff_of_pos_left he).mp hprod
    apply le_trans _ (le_max_left _ _)
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    by_contra! hgt
    have hpos : 0 < α + 2 + 2 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
    have hstrict := mul_pos (show 0 < α + 2 - 2 * Real.sqrt 2 by linarith) hpos
    nlinarith only [hstrict, hsquare, hpoly]

/-- T4c. A budget-feasible rule with admissible outputs and weak DSIC for its
first agent cannot guarantee an egalitarian factor above the stated bound. -/
theorem egalitarian_universal_upper_bound (e : ℝ) (he₀ : 0 < e) (he₁ : e < 1)
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hbudget : ∀ A B, IsU A → IsU B → len (f A B) ≤ e)
    (hdsic : ∀ A X B, IsU A → IsU X → IsU B →
      len (f X B ∩ A) ≤ len (f A B ∩ A))
    (hvalid : ∀ A B, IsU A → IsU B → IsU (f A B))
    (α : ℝ) (hα : 0 ≤ α)
    (happrox : ∀ A B, IsU A → IsU B →
      α * optEgal e A B ≤ min (len (f A B ∩ A)) (len (f A B ∩ B))) :
    α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * e / (1 + e)) := by
  let L := Icc (0 : ℝ) (1 / 2)
  let R := Icc (1 / 2 : ℝ) 1
  have hL : IsU L := IsU.of_Icc (by norm_num) le_rfl (by norm_num)
  have hR : IsU R := IsU.of_Icc (by norm_num) (by norm_num) le_rfl
  have hlenL : len L = 1 / 2 := by
    rw [len_Icc le_rfl (by norm_num) (by norm_num), sub_zero]
  have hlenR : len R = 1 / 2 := by
    rw [len_Icc (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hunion : L ∪ R = unitSet :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hnull : len (L ∩ R) = 0 := by
    have hinter : L ∩ R = {(1 / 2 : ℝ)} := by
      ext t
      simp only [L, R, mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hle⟩, ⟨hge, _⟩⟩
        exact le_antisymm hle hge
      · rintro rfl
        norm_num
    simp [hinter, len, measureReal_def]
  have hopt : optEgal e L R = e / 2 := by
    rw [optEgal_with_half hL.measurableSet hR.measurableSet hlenL.ge hlenR
      (by rw [hnull]; exact he₀.le), hnull, add_zero, min_eq_right (by linarith)]
  let Y := f L R
  let P := L ∪ Y
  let Z := f P R
  have hY : IsU Y := hvalid L R hL hR
  have hP : IsU P := hL.union hY
  have hYlen : len Y = len (Y ∩ L) + len (Y ∩ R) := by
    have hunionY : (Y ∩ L) ∪ (Y ∩ R) = Y := by
      rw [← inter_union_distrib_left, hunion, inter_eq_left.mpr hY.subset_unit]
    have hsubset : (Y ∩ L) ∩ (Y ∩ R) ⊆ L ∩ R := fun _ ht => ⟨ht.1.2, ht.2.2⟩
    have hnullY : len ((Y ∩ L) ∩ (Y ∩ R)) = 0 :=
      measureReal_mono_null hsubset hnull
    simpa only [hunionY] using
      (len_union_of_null_inter (hY.measurableSet.inter hR.measurableSet) hnullY)
  have hcommon : len (P ∩ R) = len (Y ∩ R) := by
    have hnullP : len ((L ∩ R) ∩ (Y ∩ R)) = 0 :=
      measureReal_mono_null (μ := μ) inter_subset_left hnull
    rw [show P ∩ R = (L ∩ R) ∪ (Y ∩ R) from union_inter_distrib_right ..,
      len_union_of_null_inter (hY.measurableSet.inter hR.measurableSet) hnullP, hnull, zero_add]
  have hfirst := happrox L R hL hR
  rw [hopt, le_min_iff] at hfirst
  have hx : α * (e / 2) ≤ len (Y ∩ L) := hfirst.1
  have hy : α * (e / 2) ≤ len (Y ∩ R) := hfirst.2
  have hoptP : optEgal e P R = min (1 / 2) ((e + len (Y ∩ R)) / 2) := by
    have hcap : len (P ∩ R) ≤ e := by
      rw [hcommon]
      exact (len_mono inter_subset_left).trans (hbudget L R hL hR)
    rw [optEgal_with_half hP.measurableSet hR.measurableSet
      (hlenL.ge.trans (len_mono (show L ⊆ P from subset_union_left))) hlenR hcap, hcommon]
  -- At the enlarged profile, the first agent can secure all of Y by reporting L.
  have hsecure : len Y ≤ len (Z ∩ P) := by
    have h := hdsic P L R hP hL hR
    change len (Y ∩ P) ≤ len (Z ∩ P) at h
    rwa [inter_eq_left.mpr (show Y ⊆ P from subset_union_right)] at h
  have hsplitZ : len (Z ∩ P) + len (Z \ P) = len Z :=
    measureReal_inter_add_sdiff hP.measurableSet
  have hsplitR : len ((Z ∩ R) ∩ P) + len ((Z ∩ R) \ P) = len (Z ∩ R) :=
    measureReal_inter_add_sdiff hP.measurableSet
  have hinside : len ((Z ∩ R) ∩ P) ≤ len (Y ∩ R) := by
    rw [← hcommon]
    exact len_mono fun _ ht => ⟨ht.2, ht.1.2⟩
  have houtside : len ((Z ∩ R) \ P) ≤ len (Z \ P) :=
    len_mono fun _ ht => ⟨ht.1.1, ht.2⟩
  have hpayoff : len (Z ∩ R) ≤ e - len (Y ∩ L) := by
    have hcap : len Z ≤ e := hbudget P R hP hR
    linarith
  have hsecond : α * optEgal e P R ≤ len (Z ∩ R) :=
    (happrox P R hP hR).trans (min_le_right _ _)
  have hbench : min (1 / 2) (e * (1 + α / 2) / 2) ≤ optEgal e P R := by
    rw [hoptP]
    exact min_le_min le_rfl (by linarith only [hy])
  apply approximation_bound he₀ hα
  calc
    α * min (1 / 2) (e * (1 + α / 2) / 2) ≤ α * optEgal e P R :=
      mul_le_mul_of_nonneg_left hbench hα
    _ ≤ len (Z ∩ R) := hsecond
    _ ≤ e - α * e / 2 := by linarith only [hpayoff, hx]

/-- Finite interval unions, temporarily allowing empty and degenerate pieces. -/
private inductive Pieces : Set ℝ → Prop
  | empty : Pieces ∅
  | icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : Pieces (Icc a b)
  | union {S T : Set ℝ} : Pieces S → Pieces T → Pieces (S ∪ T)

private theorem Pieces.subset_unit {S : Set ℝ} (hS : Pieces S) : S ⊆ unitSet := by
  induction hS with
  | empty => exact empty_subset _
  | icc ha hb => exact Icc_subset_Icc ha hb
  | union _ _ ihS ihT => exact union_subset ihS ihT

private theorem IsU.pieces {S : Set ℝ} (hS : IsU S) : Pieces S := by
  classical
  obtain ⟨s, hs, hlt, hb, rfl⟩ := hS
  clear hs hlt
  induction s using Finset.induction_on with
  | empty => simpa using Pieces.empty
  | insert p s hp ih =>
    rw [Finset.set_biUnion_insert]
    exact (Pieces.icc (hb p (Finset.mem_insert_self ..)).1
      (hb p (Finset.mem_insert_self ..)).2).union
      (ih fun q hq => hb q (Finset.mem_insert_of_mem hq))

private theorem Pieces.inter_icc {S : Set ℝ} (hS : Pieces S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) : Pieces (S ∩ Icc a b) := by
  induction hS with
  | empty => simpa using Pieces.empty
  | icc _ _ =>
    rw [Icc_inter_Icc]
    exact .icc (ha.trans le_sup_right) (inf_le_right.trans hb)
  | union _ _ ihS ihT =>
    rw [union_inter_distrib_right]
    exact ihS.union ihT

private theorem Pieces.inter {S T : Set ℝ} (hS : Pieces S) (hT : Pieces T) :
    Pieces (S ∩ T) := by
  induction hT with
  | empty => simpa using Pieces.empty
  | icc ha hb => exact hS.inter_icc ha hb
  | union _ _ ihT ihU =>
    rw [inter_union_distrib_left]
    exact ihT.union ihU

private theorem ae_set_refl (S : Set ℝ) : S =ᵐ[μ] S :=
  Filter.Eventually.of_forall fun _ => Iff.rfl

private def AEPieces (S : Set ℝ) : Prop := ∃ T, Pieces T ∧ S =ᵐ[μ] T

private theorem Pieces.aePieces {S : Set ℝ} (h : Pieces S) : AEPieces S :=
  ⟨S, h, (ae_set_refl _)⟩

private theorem AEPieces.union {S T : Set ℝ} (hS : AEPieces S) (hT : AEPieces T) :
    AEPieces (S ∪ T) := by
  obtain ⟨S', hs, es⟩ := hS
  obtain ⟨T', ht, et⟩ := hT
  exact ⟨_, hs.union ht, ae_eq_set_union es et⟩

private theorem AEPieces.inter {S T : Set ℝ} (hS : AEPieces S) (hT : AEPieces T) :
    AEPieces (S ∩ T) := by
  obtain ⟨S', hs, es⟩ := hS
  obtain ⟨T', ht, et⟩ := hT
  exact ⟨_, hs.inter ht, ae_eq_set_inter es et⟩

private theorem AEPieces.sdiff_icc {S : Set ℝ} (hS : AEPieces S) (a b : ℝ) :
    AEPieces (S \ Icc a b) := by
  obtain ⟨T, ht, he⟩ := hS
  let U := (T ∩ Icc 0 (min a 1)) ∪ (T ∩ Icc (max b 0) 1)
  refine ⟨U, (ht.inter_icc le_rfl (min_le_right ..)).union
    (ht.inter_icc (le_max_right ..) le_rfl), ?_⟩
  apply (ae_eq_set_sdiff he (ae_set_refl (Icc a b))).trans
  filter_upwards [μ.ae_ne a, μ.ae_ne b] with x hxa hxb
  change (x ∈ T ∧ ¬ (a ≤ x ∧ x ≤ b)) ↔
    (x ∈ T ∧ (0 ≤ x ∧ x ≤ min a 1)) ∨ (x ∈ T ∧ (max b 0 ≤ x ∧ x ≤ 1))
  by_cases hx : x ∈ T
  · have hunit := ht.subset_unit hx
    simp only [hx, true_and, le_min_iff, max_le_iff]
    rcases hunit with ⟨hx0, hx1⟩
    constructor
    · intro h
      by_cases hax : a ≤ x
      · have : b ≤ x := le_of_lt (lt_of_not_ge fun hxb' => h ⟨hax, hxb'⟩)
        exact Or.inr ⟨⟨this, hx0⟩, hx1⟩
      · exact Or.inl ⟨hx0, le_of_not_ge hax, hx1⟩
    · rintro (⟨_, h, _⟩ | ⟨⟨h, _⟩, _⟩) ⟨h', h''⟩
      · exact hxa (le_antisymm h h')
      · exact hxb (le_antisymm h'' h)
  · simp [hx]

private theorem AEPieces.sdiff_pieces {S T : Set ℝ} (hS : AEPieces S) (hT : Pieces T) :
    AEPieces (S \ T) := by
  induction hT generalizing S with
  | empty => simpa using hS
  | icc _ _ => exact hS.sdiff_icc _ _
  | union _ _ ihT ihU =>
    rw [← sdiff_sdiff]
    exact ihU (ihT hS)

private theorem AEPieces.sdiff {S T : Set ℝ} (hS : AEPieces S) (hT : AEPieces T) :
    AEPieces (S \ T) := by
  obtain ⟨T', ht, he⟩ := hT
  obtain ⟨U, hu, eu⟩ := hS.sdiff_pieces ht
  exact ⟨U, hu, (ae_eq_set_sdiff (ae_set_refl _) he).trans eu⟩

private theorem Pieces.legal_or_null {S : Set ℝ} (hS : Pieces S) :
    (∃ T, IsU T ∧ S =ᵐ[μ] T) ∨ S =ᵐ[μ] (∅ : Set ℝ) := by
  induction hS with
  | empty => exact Or.inr (ae_set_refl _)
  | @icc a b ha hb =>
    by_cases h : a < b
    · exact Or.inl ⟨_, IsU.of_Icc h ha hb, (ae_set_refl _)⟩
    · right
      filter_upwards [μ.ae_ne a] with x hx
      change (a ≤ x ∧ x ≤ b) ↔ False
      exact iff_false_intro fun hx' => hx (le_antisymm (hx'.2.trans (le_of_not_gt h)) hx'.1)
  | union _ _ ihS ihT =>
    rcases ihS with ⟨S', hS', es⟩ | es <;> rcases ihT with ⟨T', hT', et⟩ | et
    · exact Or.inl ⟨_, hS'.union hT', ae_eq_set_union es et⟩
    · exact Or.inl ⟨_, hS', by simpa using ae_eq_set_union es et⟩
    · exact Or.inl ⟨_, hT', by simpa using ae_eq_set_union es et⟩
    · exact Or.inr (by simpa using ae_eq_set_union es et)

private theorem AEPieces.legal {S : Set ℝ} (hS : AEPieces S) (hp : 0 < len S) :
    ∃ T, IsU T ∧ S =ᵐ[μ] T := by
  obtain ⟨U, hu, he⟩ := hS
  rcases hu.legal_or_null with ⟨T, ht, et⟩ | et
  · exact ⟨T, ht, he.trans et⟩
  · have hz : len S = 0 := by simpa [len] using measureReal_congr (he.trans et)
    exact (hp.ne' hz).elim

private theorem len_congr {S T : Set ℝ} (h : S =ᵐ[μ] T) : len S = len T :=
  measureReal_congr h

private theorem len_nonneg (S : Set ℝ) : 0 ≤ len S := measureReal_nonneg

private theorem unit_legal : IsU unitSet := IsU.of_Icc zero_lt_one le_rfl le_rfl

/-- An IVT cut of a measurable reservoir; the cut is literally inside it. -/
private theorem cutoff {S : Set ℝ} (hu : S ⊆ unitSet)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ len S) :
    ∃ t ∈ unitSet, len (S ∩ Icc 0 t) = c := by
  let F := fun t : ℝ => len (S ∩ Iic t)
  have hmono : Monotone F := fun _ _ h => len_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr h))
  have hstep : ∀ x y : ℝ, x ≤ y → F y - F x ≤ y - x := by
    intro x y hxy
    have hsplit : len ((S ∩ Iic y) \ Iic x) + F x = F y := by
      simpa only [F, len, inter_assoc, inter_eq_right.mpr (Iic_subset_Iic.mpr hxy)] using
        (measureReal_sdiff_add_inter (μ := μ) (s := S ∩ Iic y) (t := Iic x) measurableSet_Iic)
    have hle : len ((S ∩ Iic y) \ Iic x) ≤ y - x := by
      calc
        _ ≤ len (Icc x y) := len_mono (S := (S ∩ Iic y) \ Iic x) fun _ h =>
          ⟨le_of_lt (lt_of_not_ge h.2), h.1.2⟩
        _ ≤ volume.real (Icc x y) := by
          rw [len, measureReal_restrict_apply measurableSet_Icc]
          exact measureReal_mono inter_subset_left (by simp [Real.volume_Icc])
        _ = _ := Real.volume_real_Icc_of_le hxy
    linarith
  have hLip : LipschitzWith 1 F := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (F x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (hmono h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hstep x y h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hstep y x h
  have hzero : F 0 = 0 := by
    apply measureReal_mono_null (μ := μ) (s₂ := ({0} : Set ℝ)) _ (by simp [measureReal_def])
    exact fun _ h => mem_singleton_iff.mpr (le_antisymm h.2 (hu h.1).1)
  have hone : F 1 = len S :=
    congrArg len (inter_eq_left.mpr (fun _ h => (hu h).2))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hLip.continuous.continuousOn
    (show c ∈ Icc (F 0) (F 1) by rw [hzero, hone]; exact ⟨hc₀, hc⟩)
  refine ⟨t, ht, ?_⟩
  convert he using 1
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hu h.1).1, h.2⟩⟩

private theorem pieces_cut {S : Set ℝ} (hS : AEPieces S) (hm : MeasurableSet S)
    (hu : S ⊆ unitSet) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ len S) :
    ∃ C, AEPieces C ∧ MeasurableSet C ∧ C ⊆ S ∧ len C = c := by
  obtain ⟨t, ht, he⟩ := cutoff hu hc₀ hc
  exact ⟨_, hS.inter (Pieces.icc le_rfl ht.2).aePieces,
    hm.inter measurableSet_Icc, inter_subset_left, he⟩

/-- Cut from the desired part of the reservoir first, then from its complement. -/
private theorem priority_cut {B V : Set ℝ} (hB : IsU B) (hV : AEPieces V)
    (hm : MeasurableSet V) (hu : V ⊆ unitSet) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ len V) :
    ∃ C, AEPieces C ∧ MeasurableSet C ∧ C ⊆ V ∧ len C = c ∧
      len (B ∩ C) = min c (len (B ∩ V)) := by
  let k := min c (len (B ∩ V))
  obtain ⟨P, hp, hpm, hps, hpl⟩ := pieces_cut (hB.pieces.aePieces.inter hV)
    (hB.measurableSet.inter hm) (inter_subset_right.trans hu)
    (le_min hc₀ (len_nonneg _)) (min_le_right c (len (B ∩ V)))
  have hsplit : len (V \ B) + len (B ∩ V) = len V := by
    rw [inter_comm B V]
    exact measureReal_sdiff_add_inter hB.measurableSet
  have hpad : c - k ≤ len (V \ B) := by
    dsimp [k]
    rcases le_total c (len (B ∩ V)) with h | h
    · rw [min_eq_left h, sub_self]
      exact len_nonneg _
    · rw [min_eq_right h]
      linarith
  obtain ⟨Q, hq, hqm, hqs, hql⟩ := pieces_cut (hV.sdiff hB.pieces.aePieces)
    (hm.diff hB.measurableSet) (sdiff_subset.trans hu)
    (sub_nonneg.mpr (min_le_left c (len (B ∩ V)))) hpad
  have hd : B ∩ Q = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => (hqs hx.2).2 hx.1
  have he : P ∩ Q = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    (hqs hx.2).2 (hps hx.1).1
  refine ⟨P ∪ Q, hp.union hq, hpm.union hqm,
    union_subset (hps.trans inter_subset_right) (hqs.trans sdiff_subset), ?_, ?_⟩
  · rw [len_union_of_null_inter hqm (by simp [he, len]), hpl, hql]
    exact add_sub_cancel k c
  · rw [inter_union_distrib_left, hd, union_empty,
      inter_eq_right.mpr (hps.trans inter_subset_left), hpl]

-- At positive length the raw cut has a legal representative; at length zero
-- no legal report exists, so the raw cut is used when forming a union.
private theorem priority_cut_legal {B V : Set ℝ} (hB : IsU B) (hV : AEPieces V)
    (hm : MeasurableSet V) (hu : V ⊆ unitSet) {c : ℝ} (hc₀ : 0 < c) (hc : c ≤ len V) :
    ∃ C, IsU C ∧ (∀ᵐ x ∂μ, x ∈ C → x ∈ V) ∧ len C = c ∧
      len (B ∩ C) = min c (len (B ∩ V)) := by
  obtain ⟨D, hd, _, hsub, hlen, hcap⟩ := priority_cut hB hV hm hu hc₀.le hc
  obtain ⟨C, hC, he⟩ := hd.legal (by rwa [hlen])
  refine ⟨C, hC, ?_, (len_congr he).symm.trans hlen,
    (len_congr (ae_eq_set_inter (ae_set_refl _) he)).symm.trans hcap⟩
  filter_upwards [he] with x hx h
  exact hsub (hx.mpr h)

private theorem len_pos_of_legal {S : Set ℝ} (hS : IsU S) : 0 < len S := by
  obtain ⟨s, ⟨p, hp⟩, hlt, hb, rfl⟩ := hS
  have hm : len (Icc p.1 p.2) ≤ len (⋃ q ∈ s, Icc q.1 q.2) :=
    len_mono fun _ hx => mem_iUnion₂.mpr ⟨p, hp, hx⟩
  rw [len_Icc (hb p hp).1 (hb p hp).2 (hlt p hp).le] at hm
  exact (sub_pos.mpr (hlt p hp)).trans_le hm

/-- The first agent can recapture the source outcome outside the fixed opponent
and as much of its selection inside that opponent as the target overlap permits. -/
private theorem covering_recapture
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hvalid : ∀ A B, IsU A → IsU B → IsU (f A B))
    (hdsic : ∀ A X B, IsU A → IsU X → IsU B → len (f X B ∩ A) ≤ len (f A B ∩ A))
    (hpo : ∀ A B A' B', IsU A → IsU B → IsU A' → IsU B' →
      len (A \ B) = len (A' \ B') → len (B \ A) = len (B' \ A') →
      len (A ∩ B) = len (A' ∩ B') → len (f A B ∩ A) = len (f A' B' ∩ A'))
    {A X V : Set ℝ} (hA : IsU A) (hX : IsU X) (hV : IsU V) (hcover : A ∪ V = unitSet) :
    len (f X V \ V) + min (len (A ∩ V)) (len (f X V ∩ V)) ≤ len (f A V ∩ A) := by
  let O := f X V
  let c := len (A ∩ V)
  have hO := hvalid X V hX hV
  obtain ⟨C, hCp, hCm, hCs, hCl, hCO⟩ := priority_cut hO hV.pieces.aePieces
    hV.measurableSet hV.subset_unit (len_nonneg (A ∩ V)) (len_mono inter_subset_right)
  let W := (unitSet \ V) ∪ C
  have hwv : W ∩ V = C := by
    ext x
    have hc : x ∈ C → x ∈ V := fun h => hCs h
    change (((x ∈ unitSet ∧ x ∉ V) ∨ x ∈ C) ∧ x ∈ V) ↔ x ∈ C
    tauto
  have hwout : W \ V = unitSet \ V := by
    ext x
    have hc : x ∈ C → x ∈ V := fun h => hCs h
    change (((x ∈ unitSet ∧ x ∉ V) ∨ x ∈ C) ∧ x ∉ V) ↔ x ∈ unitSet ∧ x ∉ V
    tauto
  have haout : A \ V = unitSet \ V := by rw [← hcover, union_sdiff_distrib, sdiff_self, union_empty]
  have hwlen : len W = len A := by
    have hW : len (W \ V) + len (W ∩ V) = len W := measureReal_sdiff_add_inter hV.measurableSet
    have hA' : len (A \ V) + len (A ∩ V) = len A := measureReal_sdiff_add_inter hV.measurableSet
    rw [hwout, ← haout, hwv, hCl, hA'] at hW
    exact hW.symm
  obtain ⟨T, ht, he⟩ := ((unit_legal.pieces.aePieces.sdiff hV.pieces.aePieces).union hCp).legal
    (show 0 < len W by rw [hwlen]; exact len_pos_of_legal hA)
  have hv_eq : len (V \ W) = len (V \ A) := by
    have hW : len (V \ W) + len (V ∩ W) = len V :=
      measureReal_sdiff_add_inter ((measurableSet_Icc.diff hV.measurableSet).union hCm)
    have hA' : len (V \ A) + len (V ∩ A) = len V := measureReal_sdiff_add_inter hA.measurableSet
    rw [inter_comm V W, hwv, hCl] at hW
    rw [inter_comm V A, ← show c = len (A ∩ V) from rfl] at hA'
    linarith
  have hpo' : len (f T V ∩ T) = len (f A V ∩ A) := by
    apply hpo T V A V ht hV hA hV
    · rw [← len_congr (ae_eq_set_sdiff he (ae_set_refl _)), hwout, haout]
    · rw [← len_congr (ae_eq_set_sdiff (ae_set_refl _) he), hv_eq]
    · rw [← len_congr (ae_eq_set_inter he (ae_set_refl _)), hwv, hCl]
  have hrec : len (O ∩ W) = len (O \ V) + min c (len (O ∩ V)) := by
    have hs : O ∩ W = (O \ V) ∪ (O ∩ C) := by
      rw [inter_union_distrib_left]
      congr 1
      ext x
      have hu : x ∈ O → x ∈ unitSet := fun h => hO.subset_unit h
      change (x ∈ O ∧ x ∈ unitSet ∧ x ∉ V) ↔ (x ∈ O ∧ x ∉ V)
      tauto
    have hd : (O \ V) ∩ (O ∩ C) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hx.1.2 (hCs hx.2.2)
    have hn : len ((O \ V) ∩ (O ∩ C)) = 0 := by rw [hd]; exact measureReal_empty
    rw [hs, len_union_of_null_inter (hO.measurableSet.inter hCm) hn, hCO]
  calc
    _ = len (O ∩ W) := hrec.symm
    _ = len (O ∩ T) := len_congr (ae_eq_set_inter (ae_set_refl _) he)
    _ ≤ len (f T V ∩ T) := hdsic T X V ht hX hV
    _ = _ := hpo'

/-- Weak truthfulness and position obliviousness rule out a uniform positive
normalized egalitarian guarantee with a budget strictly below the full cake. -/
theorem position_oblivious_egalitarian_ratio_zero (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (f : Set ℝ → Set ℝ → Set ℝ)
    (hvalid : ∀ A B, IsU A → IsU B → IsU (f A B))
    (hbudget : ∀ A B, IsU A → IsU B → len (f A B) ≤ α)
    (hdsic1 : ∀ A X B, IsU A → IsU X → IsU B → len (f X B ∩ A) ≤ len (f A B ∩ A))
    (hdsic2 : ∀ A B Y, IsU A → IsU B → IsU Y → len (f A Y ∩ B) ≤ len (f A B ∩ B))
    (hpo : ∀ A B A' B', IsU A → IsU B → IsU A' → IsU B' →
      len (A \ B) = len (A' \ B') → len (B \ A) = len (B' \ A') → len (A ∩ B) = len (A' ∩ B') →
      len (f A B ∩ A) = len (f A' B' ∩ A') ∧ len (f A B ∩ B) = len (f A' B' ∩ B'))
    (γ : ℝ) (hγ : 0 < γ)
    (hnorm : ∀ A B, IsU A → IsU B → γ * len A ≤ len (f A B ∩ A) ∧ γ * len B ≤ len (f A B ∩ B)) :
    False := by
  -- The full/full outcome supplies an attained cap on all spending.
  let O := f unitSet unitSet
  let s := len O
  have hO : IsU O := hvalid _ _ unit_legal unit_legal
  have hs₀ : 0 < s := len_pos_of_legal hO
  have hsα : s ≤ α := hbudget _ _ unit_legal unit_legal
  have hs₁ : s < 1 := hsα.trans_lt hα₁
  have cap (A B : Set ℝ) (ha : IsU A) (hb : IsU B) : len (f A B) ≤ s := by
    have h1 := hdsic1 unitSet A B unit_legal ha hb
    have h2 := hdsic2 unitSet unitSet B unit_legal unit_legal hb
    rw [inter_eq_left.mpr (hvalid A B ha hb).subset_unit,
      inter_eq_left.mpr (hvalid unitSet B unit_legal hb).subset_unit] at h1
    rw [inter_eq_left.mpr (hvalid unitSet B unit_legal hb).subset_unit,
      inter_eq_left.mpr hO.subset_unit] at h2
    exact h1.trans h2
  have calibrate (V : Set ℝ) (hv : IsU V) : len (f unitSet V ∩ V) = min (len V) s := by
    apply le_antisymm
    · exact le_min (len_mono inter_subset_right)
        ((len_mono inter_subset_left).trans (cap _ _ unit_legal hv))
    · obtain ⟨T, ht, _, htlen, hc⟩ := priority_cut_legal hO unit_legal.pieces.aePieces
        measurableSet_Icc subset_rfl (len_pos_of_legal hv) (len_mono hv.subset_unit)
      have hdiffT : len (unitSet \ T) + len T = len unitSet := by
        simpa only [len, inter_eq_right.mpr ht.subset_unit] using
          (measureReal_sdiff_add_inter (μ := μ) (s := unitSet) ht.measurableSet)
      have hdiffV : len (unitSet \ V) + len V = len unitSet := by
        simpa only [len, inter_eq_right.mpr hv.subset_unit] using
          (measureReal_sdiff_add_inter (μ := μ) (s := unitSet) hv.measurableSet)
      have pe := (hpo unitSet T unitSet V unit_legal ht unit_legal hv
        (by linarith) (by simp [sdiff_eq_empty.mpr ht.subset_unit, sdiff_eq_empty.mpr hv.subset_unit])
        (by simpa only [inter_eq_right.mpr ht.subset_unit, inter_eq_right.mpr hv.subset_unit]
          using htlen)).2
      rw [inter_eq_left.mpr hO.subset_unit] at hc
      rw [← hc, ← pe]
      exact hdsic2 unitSet T unitSet unit_legal ht unit_legal
  have rec1 {A X V : Set ℝ} (ha : IsU A) (hx : IsU X) (hv : IsU V) (hu : A ∪ V = unitSet) :
      len (f X V \ V) + min (len (A ∩ V)) (len (f X V ∩ V)) ≤ len (f A V ∩ A) :=
    covering_recapture f hvalid hdsic1 (fun A B A' B' ha hb ha' hb' h1 h2 h3 =>
      (hpo A B A' B' ha hb ha' hb' h1 h2 h3).1) ha hx hv hu
  have rec2 {A B Y : Set ℝ} (ha : IsU A) (hb : IsU B) (hy : IsU Y) (hu : A ∪ B = unitSet) :
      len (f A Y \ A) + min (len (A ∩ B)) (len (f A Y ∩ A)) ≤ len (f A B ∩ B) := by
    rw [inter_comm A B]
    exact covering_recapture (fun B A => f A B)
      (fun B A hb ha => hvalid A B ha hb) (fun B Y A hb hy ha => hdsic2 A B Y ha hb hy)
      (fun B A B' A' hb ha hb' ha' h1 h2 h3 =>
        (hpo A B A' B' ha hb ha' hb' h2 h1 (by simpa only [inter_comm] using h3)).2)
      hb hy ha (by rwa [union_comm])
  -- Decompose the two utilities and the spending at a covering profile.
  have split (A B Z : Set ℝ) (ha : IsU A) (hb : IsU B) (hz : IsU Z)
      (hu : A ∪ B = unitSet) :
      len (Z ∩ A) = len (Z \ B) + len (Z ∩ (A ∩ B)) ∧
      len (Z ∩ B) = len (Z \ A) + len (Z ∩ (A ∩ B)) ∧
      len Z = len (Z \ B) + len (Z \ A) + len (Z ∩ (A ∩ B)) := by
    have hc {x : ℝ} (h : x ∈ Z) : x ∈ A ∨ x ∈ B := by
      have h' : x ∈ unitSet := hz.subset_unit h
      rwa [← hu, mem_union] at h'
    have h1set : (Z ∩ A) \ B = Z \ B := by
      ext x
      have hcov := @hc x
      change ((x ∈ Z ∧ x ∈ A) ∧ x ∉ B) ↔ x ∈ Z ∧ x ∉ B
      tauto
    have h2set : (Z ∩ B) \ A = Z \ A := by
      ext x
      have hcov := @hc x
      change ((x ∈ Z ∧ x ∈ B) ∧ x ∉ A) ↔ x ∈ Z ∧ x ∉ A
      tauto
    have h1 : len (Z \ B) + len (Z ∩ (A ∩ B)) = len (Z ∩ A) := by
      simpa only [len, h1set, inter_assoc] using
        (measureReal_sdiff_add_inter (μ := μ) (s := Z ∩ A) hb.measurableSet)
    have h2 : len (Z \ A) + len (Z ∩ (A ∩ B)) = len (Z ∩ B) := by
      simpa only [len, h2set, inter_assoc, inter_comm B A] using
        (measureReal_sdiff_add_inter (μ := μ) (s := Z ∩ B) ha.measurableSet)
    have h3 : len (Z \ B) + len (Z ∩ B) = len Z := measureReal_sdiff_add_inter hb.measurableSet
    exact ⟨h1.symm, h2.symm, by linarith⟩
  have overlap {A B : Set ℝ} (ha : IsU A) (hb : IsU B) (hu : A ∪ B = unitSet)
      (hc : len (A ∩ B) ≤ s) : len (f A B ∩ (A ∩ B)) = len (A ∩ B) := by
    let Z := f A B
    let c := len (A ∩ B)
    let z := len (Z ∩ (A ∩ B))
    have ⟨h1, h2, _⟩ := split A B Z ha hb (hvalid A B ha hb) hu
    have hrec1 := rec1 ha ha hb hu
    have hrec2 := rec2 ha hb hb hu
    change len (Z \ B) + min c (len (Z ∩ B)) ≤ len (Z ∩ A) at hrec1
    change len (Z \ A) + min c (len (Z ∩ A)) ≤ len (Z ∩ B) at hrec2
    change z = c
    apply le_antisymm (len_mono inter_subset_right)
    by_contra! hz
    have hmin1 : min c (len (Z ∩ A)) ≤ z := by linarith [hrec2, h2]
    have hmin2 : min c (len (Z ∩ B)) ≤ z := by linarith [hrec1, h1]
    have hza : len (Z ∩ A) ≤ z := (min_le_iff.mp hmin1).resolve_left (not_le_of_gt hz)
    have hzb : len (Z ∩ B) ≤ z := (min_le_iff.mp hmin2).resolve_left (not_le_of_gt hz)
    have hfromFull := rec1 ha unit_legal hb hu
    have hc' : c ≤ min (len B) s := le_min (len_mono inter_subset_right) hc
    rw [calibrate B hb, min_eq_left hc'] at hfromFull
    have hn := len_nonneg (f unitSet B \ B)
    change len (f unitSet B \ B) + c ≤ len (Z ∩ A) at hfromFull
    linarith
  -- Build a grid from disjoint covers to a cover with overlap s.
  let d := (1 - s) / 2
  let δ := γ * d
  have hd : 0 < d := by dsimp [d]; linarith
  have hδ : 0 < δ := mul_pos hγ hd
  obtain ⟨N, hN⟩ := exists_nat_gt (α / δ)
  have hNr : 0 < (N : ℝ) := (div_pos hα₀ hδ).trans hN
  let step := s / (N : ℝ)
  have hstep : 0 < step := div_pos hs₀ hNr
  have hsmall : step ≤ δ := by
    apply (div_le_iff₀ hNr).mpr
    rw [mul_comm δ]
    exact hsα.trans ((div_lt_iff₀ hδ).mp hN).le
  have htotal : (N : ℝ) * step = s := by
    dsimp [step]
    exact mul_div_cancel₀ s hNr.ne'
  let ell := fun i : ℕ => d + (i : ℝ) * step
  let L := fun i : ℕ => Icc (0 : ℝ) (ell i)
  let R := fun j : ℕ => Icc (1 - ell j) (1 : ℝ)
  have ell_lower (i : ℕ) : d ≤ ell i := by
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep.le)
  have ell_pos (i : ℕ) : 0 < ell i := hd.trans_le (ell_lower i)
  have ell_upper {i : ℕ} (hi : i ≤ N) : ell i < 1 := by
    have hh := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ (N : ℝ) by exact_mod_cast hi) hstep.le
    dsimp [ell, d] at *
    linarith
  have legalL {i : ℕ} (hi : i ≤ N) : IsU (L i) :=
    IsU.of_Icc (ell_pos i) le_rfl (ell_upper hi).le
  have legalR {j : ℕ} (hj : j ≤ N) : IsU (R j) :=
    IsU.of_Icc (by linarith [ell_pos j]) (by linarith [ell_upper hj]) le_rfl
  have lenL {i : ℕ} (hi : i ≤ N) : len (L i) = ell i := by
    change len (Icc 0 (ell i)) = ell i
    rw [len_Icc le_rfl (ell_upper hi).le (ell_pos i).le, sub_zero]
  have lenR {j : ℕ} (hj : j ≤ N) : len (R j) = ell j := by
    change len (Icc (1 - ell j) 1) = ell j
    rw [len_Icc (by linarith [ell_upper hj]) le_rfl (by linarith [ell_pos j])]
    ring
  have excess {i j t : ℕ} (hij : i + j = N + t) :
      ell i + ell j - 1 = (t : ℝ) * step := by
    have hc : (i : ℝ) + (j : ℝ) = (N : ℝ) + (t : ℝ) := by exact_mod_cast hij
    have hd' : 2 * d = 1 - s := by dsimp [d]; ring
    calc
      _ = 2 * d + ((i : ℝ) + (j : ℝ)) * step - 1 := by dsimp [ell]; ring
      _ = _ := by rw [hc, add_mul, htotal, hd']; ring
  have cover {i j t : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i + j = N + t) :
      L i ∪ R j = unitSet := by
    have hcross : 1 - ell j ≤ ell i := by
      linarith [excess hij, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hstep.le]
    apply subset_antisymm (union_subset (legalL hi).subset_unit (legalR hj).subset_unit)
    intro x hx
    rcases le_total x (ell i) with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hcross.trans h, hx.2⟩
  have len_inter {i j t : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i + j = N + t) :
      len (L i ∩ R j) = (t : ℝ) * step := by
    have ha : 0 ≤ 1 - ell j := by linarith [ell_upper hj]
    have hcross : 1 - ell j ≤ ell i := by
      linarith [excess hij, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hstep.le]
    change len (Icc 0 (ell i) ∩ Icc (1 - ell j) 1) = _
    rw [Icc_inter_Icc, sup_eq_right.mpr ha, inf_eq_left.mpr (ell_upper hi).le,
      len_Icc ha (ell_upper hi).le hcross]
    linarith [excess hij]
  let out := fun i j => f (L i) (R j)
  let x := fun i j => len (out i j \ R j)
  let y := fun i j => len (out i j \ L i)
  have grid {i j t : ℕ} (hi : i ≤ N) (hj : j ≤ N) (hij : i + j = N + t) :
      len (out i j ∩ L i) = x i j + (t : ℝ) * step ∧
      len (out i j ∩ R j) = y i j + (t : ℝ) * step ∧
      len (out i j) = x i j + y i j + (t : ℝ) * step := by
    have ha := legalL hi
    have hb := legalR hj
    have hu := cover hi hj hij
    have hc := len_inter hi hj hij
    have ht : t ≤ N := by omega
    have hsel := overlap ha hb hu (by
      rw [hc, ← htotal]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hstep.le)
    have hh := split (L i) (R j) (out i j) ha hb (hvalid _ _ ha hb) hu
    change len (out i j ∩ (L i ∩ R j)) = len (L i ∩ R j) at hsel
    rw [hsel, hc] at hh
    exact hh
  have propagate (t : ℕ) : ∀ i j : ℕ, i ≤ N → j ≤ N → i + j = N + t →
      δ ≤ x i j ∧ δ ≤ y i j := by
    induction t with
    | zero =>
      intro i j hi hj hij
      have hg := grid hi hj hij
      have hn' := hnorm _ _ (legalL hi) (legalR hj)
      rw [lenL hi, lenR hj, hg.1, hg.2.1] at hn'
      push_cast at hn'
      simp only [zero_mul, add_zero] at hn'
      exact ⟨(mul_le_mul_of_nonneg_left (ell_lower i) hγ.le).trans hn'.1,
        (mul_le_mul_of_nonneg_left (ell_lower j) hγ.le).trans hn'.2⟩
    | succ t ih =>
      intro i j hi hj hij
      have hip : 0 < i := by omega
      have hjp : 0 < j := by omega
      have hi' : i - 1 ≤ N := by omega
      have hj' : j - 1 ≤ N := by omega
      have hp : (i - 1) + j = N + t := by omega
      have hq : i + (j - 1) = N + t := by omega
      have hleft := ih (i - 1) j hi' hj hp
      have hright := ih i (j - 1) hi hj' hq
      have hl := grid hi' hj hp
      have hr := grid hi hj' hq
      have hg := grid hi hj hij
      have hc := len_inter hi hj hij
      have hu := cover hi hj hij
      have hcast : ((t + 1 : ℕ) : ℝ) * step = (t : ℝ) * step + step := by
        push_cast
        ring
      have h1 := rec1 (legalL hi) (legalL hi') (legalR hj) hu
      have h2 := rec2 (legalL hi) (legalR hj) (legalR hj') hu
      change x (i - 1) j + min (len (L i ∩ R j)) (len (out (i - 1) j ∩ R j)) ≤
        len (out i j ∩ L i) at h1
      change y i (j - 1) + min (len (L i ∩ R j)) (len (out i (j - 1) ∩ L i)) ≤
        len (out i j ∩ R j) at h2
      rw [hc, hl.2.1, hg.1, min_eq_left (by linarith [hleft.2])] at h1
      rw [hc, hr.1, hg.2.1, min_eq_left (by linarith [hright.1])] at h2
      exact ⟨hleft.1.trans (by linarith), hright.2.trans (by linarith)⟩
  have hf := propagate N N N le_rfl le_rfl rfl
  have hs := (grid le_rfl le_rfl (rfl : N + N = N + N)).2.2
  have hc := cap (L N) (R N) (legalL le_rfl) (legalR le_rfl)
  change len (out N N) ≤ s at hc
  rw [hs, htotal] at hc
  linarith [hf.1, hf.2]

#print axioms IsU
#print axioms len
#print axioms IsU.of_Icc
#print axioms IsU.subset_unit
#print axioms IsU.measurableSet
#print axioms IsU.union
#print axioms strict_dsic_impossible
#print axioms optEgal
#print axioms egalitarian_universal_upper_bound
#print axioms position_oblivious_egalitarian_ratio_zero

end CakeSharing
